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

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2111_09447.Basic

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2111_09447.Bias
import Papers.arxiv_2111_09447.Smoothness
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Bias–Variance Decomposition, Single-Draw Reduction, and L⁴ Shift Continuity

Bias–variance and law-of-total-variance decomposition (`MSE = Bias² + RVar + IVar`), `1 / B`
single-draw conditional-variance reduction for coupled-bootstrap averages, Gaussian inner-product
and norm-squared variances, and unconditional $L^4$ Gaussian-shift continuity under
`MemLp g 4 (elevatedNormalLaw θ σ β)`, formalized under standard Lean axioms.

## Main declarations

- `estimatorBias`, `reducibleVariance`, `irreducibleVariance`
- `mse_eq_bias_sq_add_variance`, `variance_eq_reducibleVariance_add_irreducibleVariance`,
  `memLp_two_cbEstimator_of_memLp_four`, `mse_cbEstimator_eq_bias_sq_add_rVar_add_iVar`
- `reducibleVariance_avg_eq_inv_mul`, `reducibleVariance_cbEstimator_eq_inv_mul`
- `variance_inner_normalMeansLaw_zero`, `cov_norm_sq_inner_normalMeans_zero`,
  `variance_norm_sq_normalMeansLaw_zero`, `tendsto_integral_norm_sub_pow_four_zero`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 4
  (`\eqref{eq:cb_bias_var}`), Section 4.2 & Appendix E.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09447

/-! ### 1. Bias–variance and law-of-total-variance decomposition -/

/-- Bias $\mathbb{E}[\hat{R}] - R$ of a scalar risk estimator `Rhat` relative to `target`. -/
def estimatorBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Rhat : Ω → ℝ)
    (target : ℝ) : ℝ := (∫ x, Rhat x ∂P) - target

theorem estimatorBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Rhat : Ω → ℝ) :
    estimatorBias P Rhat = fun target ↦ (∫ x, Rhat x ∂P) - target := by rfl

@[simp, grind =]
theorem estimatorBias_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Rhat : Ω → ℝ)
    (target : ℝ) : estimatorBias P Rhat target = (∫ x, Rhat x ∂P) - target := by rfl

/-- Reducible variance $\mathrm{RVar}(\hat{R}) = \mathbb{E}[\mathrm{Var}(\hat{R} \mid Y)]$ of a
risk estimator `Rhat` given the data vector `Y`. -/
def reducibleVariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (Y : Ω → Euc n)
    (Rhat : Ω → ℝ) : ℝ := ∫ x, ProbabilityTheory.condVarGiven Y Rhat P x ∂P

theorem reducibleVariance_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (Y : Ω → Euc n) :
    reducibleVariance P Y = fun Rhat ↦ ∫ x, ProbabilityTheory.condVarGiven Y Rhat P x ∂P := by rfl

@[simp, grind =]
theorem reducibleVariance_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (Y : Ω → Euc n) (Rhat : Ω → ℝ) :
    reducibleVariance P Y Rhat = ∫ x, ProbabilityTheory.condVarGiven Y Rhat P x ∂P := by rfl

/-- Irreducible variance $\mathrm{IVar}(\hat{R}) = \mathrm{Var}(\mathbb{E}[\hat{R} \mid Y])$ of a
risk estimator `Rhat` given the data vector `Y`. -/
def irreducibleVariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (Y : Ω → Euc n)
    (Rhat : Ω → ℝ) : ℝ := Var[ProbabilityTheory.condExpGiven Y Rhat P; P]

theorem irreducibleVariance_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (Y : Ω → Euc n) :
    irreducibleVariance P Y = fun Rhat ↦ Var[ProbabilityTheory.condExpGiven Y Rhat P; P] := by rfl

@[simp, grind =]
theorem irreducibleVariance_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (Y : Ω → Euc n) (Rhat : Ω → ℝ) :
    irreducibleVariance P Y Rhat = Var[ProbabilityTheory.condExpGiven Y Rhat P; P] := by rfl

/-- Mean squared error equals squared bias plus variance for any `L²` estimator under a
probability measure. -/
theorem mse_eq_bias_sq_add_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Rhat : Ω → ℝ} (hR : MemLp Rhat 2 P) (target : ℝ) :
    ∫ x, (Rhat x - target) ^ 2 ∂P = estimatorBias P Rhat target ^ 2 + Var[Rhat; P] := by
  let m : ℝ := ∫ x, Rhat x ∂P
  have hR_int : Integrable Rhat P := hR.integrable one_le_two
  have hcent : MemLp (fun x ↦ Rhat x - m) 2 P := hR.sub (memLp_const m)
  have hpt (x : Ω) : (Rhat x - target) ^ 2 =
      ((Rhat x - m) ^ 2 + 2 * (m - target) * (Rhat x - m)) + (m - target) ^ 2 := by ring
  have hmid_int : Integrable (fun x ↦ 2 * (m - target) * (Rhat x - m)) P :=
    (hR_int.sub (integrable_const m)).const_mul (2 * (m - target))
  have hzero : ∫ x, (Rhat x - m) ∂P = 0 := by
    rw [integral_sub hR_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ (Rhat x - m) ^ 2 + 2 * (m - target) * (Rhat x - m))
      (hcent.integrable_sq.add hmid_int) (integrable_const _),
    integral_add hcent.integrable_sq hmid_int, integral_const_mul, hzero, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul, estimatorBias_apply,
    variance_eq_integral hR.aemeasurable]; ring

/-- Law of total variance splitting `Var[Rhat; P]` into `reducibleVariance` plus
`irreducibleVariance`. -/
theorem variance_eq_reducibleVariance_add_irreducibleVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Ω → Euc n} {Rhat : Ω → ℝ}
    (hY : Measurable Y) (hR : MemLp Rhat 2 P) :
    Var[Rhat; P] = reducibleVariance P Y Rhat + irreducibleVariance P Y Rhat := by
  rw [reducibleVariance_apply, irreducibleVariance_apply]
  exact (ProbabilityTheory.integral_condVarGiven_add_variance hY hR).symm

private lemma memLp_two_norm_sq_of_memLp_four {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {P : Measure Ω} {Z : Ω → F} (hZ : MemLp Z 4 P) :
    MemLp (fun x ↦ ‖Z x‖ ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq (hZ.aestronglyMeasurable.norm.pow 2)).mpr
    (by simpa only [Pi.pow_apply, ← pow_mul] using hZ.integrable_norm_pow (p := 4) (by norm_num))

/-- First projection law on `(normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)`. -/
theorem hasLaw_fst_prod_nm {n : ℕ} (θ : Euc n) (σ : ℝ) :
    HasLaw (Prod.fst : Euc n × Euc n → Euc n) (normalMeansLaw θ σ)
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) :=
  MeasureTheory.measurePreserving_fst.hasLaw

/-- Fourth-moment integrability of first coordinate under the product normal means law. -/
theorem memLp_fst_prod_nm {n : ℕ} (θ : Euc n) (σ : ℝ) :
    MemLp (Prod.fst : Euc n × Euc n → Euc n) 4
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) :=
  (hasLaw_fst_prod_nm θ σ).memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))

/-- Fourth-moment integrability of second coordinate under the product normal means law. -/
theorem memLp_snd_prod_nm {n : ℕ} (θ : Euc n) (σ : ℝ) :
    MemLp (Prod.snd : Euc n × Euc n → Euc n) 4
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) :=
  MeasureTheory.measurePreserving_snd.hasLaw.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))

private lemma memLp_nm4_of_elev {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 ≤ β) {g : Euc n → Euc n}
    (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    MemLp g 4 (normalMeansLaw θ σ) := by
  rw [← elevatedNormalLaw_zero θ σ]
  exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ hg4

theorem memLp_two_cbEstimator_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : ∀ b, IndepFun Y (ω b) P) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    MemLp (cbEstimator σ α Y ω g) 2 P := by
  have hterm (b : Fin B) : MemLp (fun x ↦
      ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) 2 P := by
    have hW4 := (hasLaw_coupledDraw hα b hY (hω b) (hYω b)).memLp
      (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
    have hgU4 := (hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω b)).memLp_fun_comp hg4
    have hω4 := (hω b).memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
    exact (memLp_two_norm_sq_of_memLp_four (hW4.sub hgU4)).sub
      (by simpa only [div_eq_inv_mul] using (memLp_two_norm_sq_of_memLp_four hω4).const_mul α⁻¹)
  rw [cbEstimator_def]
  exact ((memLp_finsetSum Finset.univ fun b _ ↦ hterm b).const_mul (B : ℝ)⁻¹).sub
    (memLp_const ((n : ℝ) * σ ^ 2))

/-- Bias–variance–total-variance decomposition of the coupled bootstrap estimator MSE relative to
the true risk `risk θ σ g`. -/
theorem mse_cbEstimator_eq_bias_sq_add_rVar_add_iVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ}
    (hB : 0 < B) (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P) (hYω : ∀ b, IndepFun Y (ω b) P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    ∫ x, (cbEstimator σ α Y ω g x - risk θ σ g) ^ 2 ∂P =
      (elevatedRisk θ σ α g - risk θ σ g) ^ 2 +
        reducibleVariance P Y (cbEstimator σ α Y ω g) +
        irreducibleVariance P Y (cbEstimator σ α Y ω g) := by
  have hcb2 := memLp_two_cbEstimator_of_memLp_four hα hY hω hYω hg4
  rw [mse_eq_bias_sq_add_variance hcb2,
    variance_eq_reducibleVariance_add_irreducibleVariance hY_meas hcb2, estimatorBias_apply,
    integral_cbEstimator_eq_elevatedRisk hα hB hY hω hYω hg_meas
      (hg4.mono_exponent (by norm_num)), add_assoc]


/-- Joint bootstrap-draw law on `(normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)`. -/
theorem hasLaw_prod_bootstrap_local {n : ℕ} (θ : Euc n) (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    HasLaw (fun p : Euc n × Euc n ↦ p.1 + Real.sqrt α • p.2) (elevatedNormalLaw θ σ α)
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) := by
  let P0 := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  let ω1 : Fin 1 → Euc n × Euc n → Euc n := fun _ ↦ Prod.snd
  simpa only [bootstrapDraw_def, ω1] using hasLaw_bootstrapDraw (P := P0) (ω := ω1) hα (0 : Fin 1)
    MeasureTheory.measurePreserving_fst.hasLaw MeasureTheory.measurePreserving_snd.hasLaw
    (indepFun_prod measurable_id measurable_id)

private lemma measurable_inner_euc {X : Type*} [MeasurableSpace X] {n : ℕ}
    {f g : X → Euc n} (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ ⟪f x, g x⟫) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

/-- Single-draw `1 / B` conditional-variance reduction for centered additive bootstrap averages. -/
theorem reducibleVariance_avg_eq_inv_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ : ℝ} (hB : 0 < B)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (hY_meas : Measurable Y)
    (hω_meas : ∀ b, Measurable (ω b)) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    {c₀ : Euc n → ℝ} (hc₀_meas : Measurable c₀) (hc₀_int : Integrable c₀ (normalMeansLaw θ σ))
    {h : Euc n × Euc n → ℝ} (hh_meas : Measurable h)
    (hh_L2 : MemLp h 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    reducibleVariance P Y (fun x ↦ c₀ (Y x) + (B : ℝ)⁻¹ * ∑ b : Fin B, h (Y x, ω b x)) =
      (B : ℝ)⁻¹ *
        ∫ y, Var[fun z : Euc n ↦ h (y, z); normalMeansLaw 0 σ] ∂normalMeansLaw θ σ := by
  have hmY : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY_meas.comap_le
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  let μW := Measure.pi fun _ : Fin B ↦ μ0; let W : Ω → Fin B → Euc n := fun x b ↦ ω b x
  let F : CanonicalSpace n B → ℝ := fun p ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, h (p.1, p.2 b)
  let S : Ω → ℝ := fun x ↦ F (Y x, W x); let Z : Ω → ℝ := fun x ↦ c₀ (Y x)
  have hF_meas : Measurable F := Measurable.const_mul (Finset.measurable_sum _ fun b _ ↦
    hh_meas.comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd))) _
  have hF_L2 : MemLp F 2 (canonicalMeasure θ σ B) := by
    refine (memLp_finsetSum Finset.univ
      (f := fun b (p : CanonicalSpace n B) ↦ h (p.1, p.2 b)) fun b _ ↦ ?_).const_mul (B : ℝ)⁻¹
    have hpair : HasLaw (fun p : CanonicalSpace n B ↦ (canonicalY p, canonicalNoise b p))
        (μY.prod μ0) (canonicalMeasure θ σ B) :=
      ⟨(hasLaw_canonicalY θ σ B).aemeasurable.prodMk (hasLaw_canonicalNoise θ σ b).aemeasurable, by
        rw [(indepFun_canonicalY_canonicalNoise θ σ b).map_prod_eq_prod_map_map
          (hasLaw_canonicalY θ σ B).aemeasurable (hasLaw_canonicalNoise θ σ b).aemeasurable,
          (hasLaw_canonicalY θ σ B).map_eq, (hasLaw_canonicalNoise θ σ b).map_eq]⟩
    exact hpair.memLp_fun_comp hh_L2
  have hS_L2 : MemLp S 2 P :=
    (hasLaw_prod_canonicalMeasure hY hω hYω hω_indep).memLp_fun_comp hF_L2
  have hZ_int : Integrable Z P := hY.integrable_fun_comp hc₀_int
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Z :=
    hc₀_meas.stronglyMeasurable.comp_measurable (comap_measurable Y)
  have hS_int : Integrable S P := hS_L2.integrable one_le_two
  have hshift : ProbabilityTheory.condVarGiven Y (fun x ↦ Z x + S x) P =ᵐ[P]
      ProbabilityTheory.condVarGiven Y S P := by
    have h1 := ProbabilityTheory.condCov_add_stronglyMeasurable_left (hm := hmY) (Y := S + Z)
      hS_int hZ_sm hZ_int
    have h2 := ProbabilityTheory.condCov_add_stronglyMeasurable_left (hm := hmY) (Y := S)
      hS_int hZ_sm hZ_int
    rw [ProbabilityTheory.condVarGiven_def, ProbabilityTheory.condVarGiven_def,
      show (fun x ↦ Z x + S x) = S + Z from funext fun _ ↦ add_comm _ _,
      ← ProbabilityTheory.condCov_self, ← ProbabilityTheory.condCov_self _ S P]
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, ProbabilityTheory.condCov_comm _ S (S + Z) P, hx2,
      ProbabilityTheory.condCov_comm _ S S P]
  have hW_map : P.map W = μW := by
    rw [hω_indep.map_fun_eq_pi_map fun b ↦ (hω b).aemeasurable]
    congr 1; ext b : 1; exact (hω b).map_eq
  have hce1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmY (comap_measurable Y) (Measurable.of_eval hω_meas) hYω.symm
    hF_meas.stronglyMeasurable hS_int
  have hce2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmY (comap_measurable Y) (Measurable.of_eval hω_meas) hYω.symm
    (hF_meas.mul hF_meas).stronglyMeasurable (hS_L2.integrable_mul hS_L2)
  rw [hW_map] at hce1 hce2
  let V : Euc n → ℝ := fun y ↦
    (∫ z, F (y, z) * F (y, z) ∂μW) - (∫ z, F (y, z) ∂μW) * (∫ z, F (y, z) ∂μW)
  have hV_sm : StronglyMeasurable V :=
    (hF_meas.mul hF_meas).stronglyMeasurable.integral_prod_right'.sub
      (hF_meas.stronglyMeasurable.integral_prod_right'.mul
        hF_meas.stronglyMeasurable.integral_prod_right')
  have hcondVar_ae : ProbabilityTheory.condVarGiven Y S P =ᵐ[P] fun x ↦ V (Y x) := by
    rw [ProbabilityTheory.condVarGiven_def, ← ProbabilityTheory.condCov_self]
    filter_upwards [ProbabilityTheory.condCov_ae_eq_condExp_mul_sub_mul_condExp hmY hS_L2 hS_L2,
      hce1, hce2] with x hx h1 h2
    simp only [Pi.sub_apply, Pi.mul_apply] at hx h2 ⊢
    refine hx.trans ?_
    change P[fun u ↦ F (Y u, W u) * F (Y u, W u) | MeasurableSpace.comap Y inferInstance] x -
      P[fun u ↦ F (Y u, W u) | MeasurableSpace.comap Y inferInstance] x *
        P[fun u ↦ F (Y u, W u) | MeasurableSpace.comap Y inferInstance] x = V (Y x)
    dsimp only [W, V] at h1 h2 ⊢; rw [h2, h1]
  have hcomp_V : ∫ x, V (Y x) ∂P = ∫ y, V y ∂μY := by
    simpa only [Function.comp_def] using hY.integral_comp hV_sm.aestronglyMeasurable
  rw [reducibleVariance_apply, integral_congr_ae (hshift.trans hcondVar_ae),
    hcomp_V, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hh_L2.integrable_sq.prod_right_ae] with y hy2
  have hy_L2 : MemLp (fun z : Euc n ↦ h (y, z)) 2 μ0 :=
    (memLp_two_iff_integrable_sq
      (hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hy2
  have hb_L2 (b : Fin B) : MemLp (fun z : Fin B → Euc n ↦ h (y, z b)) 2 μW :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin B ↦ μ0) b).hasLaw.memLp_fun_comp hy_L2
  have hFy_L2 : MemLp (fun z : Fin B → Euc n ↦ F (y, z)) 2 μW :=
    (memLp_finsetSum Finset.univ fun b _ ↦ hb_L2 b).const_mul (B : ℝ)⁻¹
  have hV_eq : V y = Var[fun z : Fin B → Euc n ↦ F (y, z); μW] := by
    have hcov := covariance_eq_sub hFy_L2 hFy_L2
    rw [covariance_self hFy_L2.aemeasurable] at hcov; exact hcov.symm
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [hV_eq, show (fun z : Fin B → Euc n ↦ F (y, z)) =
      fun z ↦ (B : ℝ)⁻¹ * (∑ b : Fin B, fun w : Fin B → Euc n ↦ h (y, w b)) z by ext z; simp [F],
    variance_const_mul,
    variance_sum_pi (μ := fun _ : Fin B ↦ μ0) (X := fun _ u ↦ h (y, u)) (fun _ ↦ hy_L2),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  dsimp only [μ0]; field_simp [hB0]

/-- Square-integrability of `⟪z, v(y, z)⟫` under the product normal means law when `v ∈ L⁴`. -/
theorem memLp_inner_snd_of_memLp_four {n : ℕ} {θ : Euc n} {σ : ℝ}
    {v : Euc n × Euc n → Euc n}
    (hv : MemLp v 4 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) :
    MemLp (fun p : Euc n × Euc n ↦ ⟪p.2, v p⟫) 2
      ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) := by
  have hp2 := memLp_snd_prod_nm θ σ
  have hm := hp2.aestronglyMeasurable.inner (𝕜 := ℝ) hv.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine ((memLp_two_norm_sq_of_memLp_four hp2).integrable_mul
    (memLp_two_norm_sq_of_memLp_four hv)).mono' (hm.pow 2) (.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := abs_le.mp (abs_real_inner_le_norm p.2 (v p))
  nlinarith [norm_nonneg p.2, norm_nonneg (v p)]

private lemma cb_singleDraw_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (g : Euc n → Euc n) (y z : Euc n) :
    ‖(y - (Real.sqrt α)⁻¹ • z) - g (y + Real.sqrt α • z)‖ ^ 2 - ‖z‖ ^ 2 / α =
      ‖y - g (y + Real.sqrt α • z)‖ ^ 2 -
        (2 / Real.sqrt α) * ⟪z, y - g (y + Real.sqrt α • z)⟫ := by
  have hsq_pos : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  rw [show (y - (Real.sqrt α)⁻¹ • z) - g (y + Real.sqrt α • z) =
      (y - g (y + Real.sqrt α • z)) - (Real.sqrt α)⁻¹ • z by abel,
    norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α)),
    inner_smul_right, real_inner_comm z (y - g (y + Real.sqrt α • z)), mul_pow, inv_pow,
    Real.sq_sqrt hα.le]
  field_simp [hα.ne', hsq_pos]; ring

/-- Single-draw `1 / B` reduction for `reducibleVariance` of `cbEstimator`: conditional on `Y`,
the coupled bootstrap summands are i.i.d. and each summand simplifies pointwise via
`‖(y - z / √α) - g(y + √α z)‖^2 - ‖z‖^2 / α = ‖y - g(y + √α z)‖^2 - (2 / √α) ⟪z, y - g(y + √α z)⟫`.
-/
theorem reducibleVariance_cbEstimator_eq_inv_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 0 < B) (hα : 0 < α)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ α)) :
    reducibleVariance P Y (cbEstimator σ α Y ω g) =
      (B : ℝ)⁻¹ * ∫ y,
        Var[fun z : Euc n ↦
          ‖y - g (y + Real.sqrt α • z)‖ ^ 2 -
            (2 / Real.sqrt α) * ⟪z, y - g (y + Real.sqrt α • z)⟫;
          normalMeansLaw 0 σ] ∂normalMeansLaw θ σ := by
  let h : Euc n × Euc n → ℝ := fun p ↦
    ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 -
      (2 / Real.sqrt α) * ⟪p.2, p.1 - g (p.1 + Real.sqrt α • p.2)⟫
  have hdiff : Measurable (fun p : Euc n × Euc n ↦ p.1 - g (p.1 + Real.sqrt α • p.2)) :=
    measurable_fst.sub
      (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))
  have hh_meas : Measurable h :=
    (hdiff.norm.pow_const 2).sub ((measurable_inner_euc measurable_snd hdiff).const_mul _)
  have hd4 :=
    (memLp_fst_prod_nm θ σ).sub ((hasLaw_prod_bootstrap_local θ σ hα.le).memLp_fun_comp hg4)
  have hh_L2 : MemLp h 2 ((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) :=
    (memLp_two_norm_sq_of_memLp_four hd4).sub
      ((memLp_inner_snd_of_memLp_four hd4).const_mul (2 / Real.sqrt α))
  have hcb_eq : cbEstimator σ α Y ω g =
      fun x ↦ -(n : ℝ) * σ ^ 2 + (B : ℝ)⁻¹ * ∑ b : Fin B, h (Y x, ω b x) := by
    ext x; rw [cbEstimator_apply]
    simp only [coupledDraw_apply, bootstrapDraw_apply, cb_singleDraw_eq hα g]; dsimp only [h]; ring
  rw [hcb_eq]
  exact reducibleVariance_avg_eq_inv_mul hB hY_meas hω_meas hY hω hYω hω_indep
    measurable_const (integrable_const _) hh_meas hh_L2

/-- Exact variance `σ ^ 2 * ‖u‖ ^ 2` of the linear functional `z ↦ ⟪z, u⟫` under
`normalMeansLaw 0 σ`. -/
theorem variance_inner_normalMeansLaw_zero {n : ℕ} (σ : ℝ) (u : Euc n) :
    Var[fun z : Euc n ↦ ⟪z, u⟫; normalMeansLaw 0 σ] = σ ^ 2 * ‖u‖ ^ 2 := by
  have hz (i : Fin n) : MemLp (fun z : Euc n ↦ z i) 2 (normalMeansLaw 0 σ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have hcov (i j : Fin n) :
      cov[fun z : Euc n ↦ z i, fun z : Euc n ↦ z j; normalMeansLaw 0 σ] =
        if i = j then σ ^ 2 else 0 := by
    rw [normalMeansLaw_def, ProbabilityTheory.covariance_eval_multivariateGaussian
      (Matrix.PosSemidef.one.smul (sq_nonneg σ)) i j]; simp [Matrix.one_apply]
  have hpt : (fun z : Euc n ↦ ⟪z, u⟫) = ∑ i : Fin n, fun z : Euc n ↦ u i * z i := by
    ext z; simp only [Finset.sum_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hpt, variance_sum (fun i ↦ (hz i).const_mul (u i))]
  have hrow (i : Fin n) : (∑ j : Fin n, cov[fun z : Euc n ↦ u i * z i,
      fun z : Euc n ↦ u j * z j; normalMeansLaw 0 σ]) = σ ^ 2 * u i ^ 2 := by
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov i]
    simp [sq, mul_comm, mul_left_comm]
  simp_rw [hrow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; congr 1
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]).symm

private lemma add_three_pow_four_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h1 2]

/-- Unconditional $L^4$ Gaussian-shift continuity: if `0 < β` and `g` is measurable with
`MemLp g 4 (elevatedNormalLaw θ σ β)`, then
`∫ p, ‖g p.1 - g (p.1 + √α • p.2)‖ ^ 4 ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) → 0`
as `α → 0⁺`, without any smoothness or continuity hypothesis on `g`. -/
theorem tendsto_integral_norm_sub_pow_four_zero {n : ℕ} {θ : Euc n} {σ β : ℝ} (hβ : 0 < β)
    {g : Euc n → Euc n} (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    Tendsto (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
      ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) (𝓝[>] 0) (𝓝 0) := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  have hg4_0 := memLp_nm4_of_elev hβ.le hg4
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / 108; have hη : 0 < η := by positivity
  let r : ℝ := η ^ ((1 : ℝ) / 4); have hr : 0 < r := Real.rpow_pos_of_pos hη _
  obtain ⟨φ, hφ_close, hφ_L4⟩ :=
    hg4_0.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hr)
  have hdiff_0 := hg4_0.sub hφ_L4
  have hdiff_fun : MemLp (fun y ↦ g y - φ y) 4 (normalMeansLaw θ σ) := hdiff_0
  have hint_0_le : ∫ y, ‖g y - φ y‖ ^ 4 ∂normalMeansLaw θ σ ≤ η := by
    have heq := hdiff_fun.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
    change eLpNorm (fun y ↦ g y - φ y) 4 (normalMeansLaw θ σ) ≤ ENNReal.ofReal r at hφ_close
    rw [heq] at hφ_close; simp only [ENNReal.toReal_ofNat] at hφ_close
    have hnn : 0 ≤ ∫ y, ‖g y - φ y‖ ^ (4 : ℝ) ∂normalMeansLaw θ σ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow4 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
      ((ENNReal.ofReal_le_ofReal_iff hr.le).mp hφ_close) (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul hnn, inv_mul_cancel₀ (by norm_num), Real.rpow_one,
      show r ^ (4 : ℝ) = η by
        rw [← Real.rpow_mul hη.le, show (1 : ℝ) / 4 * 4 = 1 by ring, Real.rpow_one]] at hpow4
    simpa only [Real.rpow_ofNat] using hpow4
  have hφ_bdd (ν : Measure (Euc n)) [IsFiniteMeasure ν] : MemLp (fun y ↦ φ y) 4 ν :=
    MemLp.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
      (.of_forall fun y ↦ BoundedContinuousFunction.norm_coe_le_norm φ y)
  have hdiff_β_int : Integrable (fun y ↦ ‖g y - φ y‖ ^ 4) (elevatedNormalLaw θ σ β) := by
    simpa only [Pi.sub_apply] using
      (hg4.sub (hφ_bdd _)).integrable_norm_pow (p := 4) (by norm_num)
  have htend_elev : Tendsto (fun α ↦ ∫ y, ‖g y - φ y‖ ^ 4 ∂elevatedNormalLaw θ σ α) (𝓝[>] 0)
      (𝓝 (∫ y, ‖g y - φ y‖ ^ 4 ∂normalMeansLaw θ σ)) := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico 0 β] 0 := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hβ) fun _ hx ↦ ⟨hx.1.le, hx.2⟩))
    have hcont := (contDiffOn_integral_elevatedNormalLaw_top hβ hdiff_β_int).continuousOn 0
      ⟨le_rfl, hβ⟩
    simpa only [elevatedNormalLaw_zero] using hcont.tendsto.mono_left hle
  have htend_φ : Tendsto (fun α : ℝ ↦ ∫ p : Euc n × Euc n,
      ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Euc n × Euc n, (0 : ℝ) ∂Q := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * ‖φ‖) ^ 4)
      (.of_forall fun α ↦ by fun_prop) (.of_forall fun α ↦ .of_forall fun p ↦ ?_)
      (integrable_const _) (.of_forall fun p ↦ ?_)
    · have hnorm_le := norm_sub_le (φ p.1) (φ (p.1 + Real.sqrt α • p.2))
      have h1 := BoundedContinuousFunction.norm_coe_le_norm φ p.1
      have h2 := BoundedContinuousFunction.norm_coe_le_norm φ (p.1 + Real.sqrt α • p.2)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans (by linarith)) 4
    · have hcont_α : Continuous (fun α : ℝ ↦ ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4) := by
        fun_prop
      simpa using (hcont_α.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∫ y, ‖g y - φ y‖ ^ 4 ∂elevatedNormalLaw θ σ α < (3 / 2) * η :=
    htend_elev.eventually (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ∫ p : Euc n × Euc n, ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q < η :=
    htend_φ.eventually (Iio_mem_nhds hη)
  filter_upwards [hev1, hev2, Ioo_mem_nhdsGT hβ] with α hα1 hα2 hα_mem
  have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα_mem.1])
      hα_mem.2.le hg4
  have hg_Q1 : MemLp (fun p : Euc n × Euc n ↦ g p.1) 4 Q :=
    (hasLaw_fst_prod_nm θ σ).memLp_fun_comp hg4_0
  have hg_Q2 : MemLp (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (hasLaw_prod_bootstrap_local θ σ hα_mem.1.le).memLp_fun_comp hgα
  have hφ_Q1 : MemLp (fun p : Euc n × Euc n ↦ φ p.1) 4 Q :=
    (hasLaw_fst_prod_nm θ σ).memLp_fun_comp hφ_L4
  have hφ_Q2 : MemLp (fun p : Euc n × Euc n ↦ φ (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (hasLaw_prod_bootstrap_local θ σ hα_mem.1.le).memLp_fun_comp (hφ_bdd _)
  have hi1 : Integrable (fun p : Euc n × Euc n ↦ ‖g p.1 - φ p.1‖ ^ 4) Q :=
    (hg_Q1.sub hφ_Q1).integrable_norm_pow (p := 4) (by norm_num)
  have hi2 : Integrable (fun p : Euc n × Euc n ↦ ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4) Q :=
    (hφ_Q1.sub hφ_Q2).integrable_norm_pow (p := 4) (by norm_num)
  have hi3 : Integrable (fun p : Euc n × Euc n ↦
      ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4) Q :=
    (hφ_Q2.sub hg_Q2).integrable_norm_pow (p := 4) (by norm_num)
  have heq1 : ∫ p : Euc n × Euc n, ‖g p.1 - φ p.1‖ ^ 4 ∂Q =
      ∫ y, ‖g y - φ y‖ ^ 4 ∂normalMeansLaw θ σ :=
    (hasLaw_fst_prod_nm θ σ).integral_comp (f := fun y ↦ ‖g y - φ y‖ ^ 4)
      (hdiff_0.integrable_norm_pow (p := 4) (by norm_num)).aestronglyMeasurable
  have heq3 : ∫ p : Euc n × Euc n,
      ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q =
      ∫ y, ‖g y - φ y‖ ^ 4 ∂elevatedNormalLaw θ σ α := by
    have hrev : (fun p : Euc n × Euc n ↦
        ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4) =
        fun p ↦ ‖g (p.1 + Real.sqrt α • p.2) - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 := by
      ext p; rw [norm_sub_rev]
    rw [hrev]
    exact (hasLaw_prod_bootstrap_local θ σ hα_mem.1.le).integral_comp
      (f := fun y ↦ ‖g y - φ y‖ ^ 4)
      ((hgα.sub (hφ_bdd _)).integrable_norm_pow (p := 4) (by norm_num)).aestronglyMeasurable
  have hsum : ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q ≤
      27 * ((∫ p, ‖g p.1 - φ p.1‖ ^ 4 ∂Q) +
        (∫ p, ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
        (∫ p, ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) := by
    have hadd12 : (∫ p, ‖g p.1 - φ p.1‖ ^ 4 ∂Q) +
        (∫ p, ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) =
        ∫ p, (‖g p.1 - φ p.1‖ ^ 4 + ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4) ∂Q :=
      (integral_add hi1 hi2).symm
    have hadd123 : (∫ p, ‖g p.1 - φ p.1‖ ^ 4 ∂Q) +
        (∫ p, ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
        (∫ p, ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) =
        ∫ p, (‖g p.1 - φ p.1‖ ^ 4 + ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 +
          ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4) ∂Q := by
      rw [hadd12]; exact (integral_add (hi1.add hi2) hi3).symm
    rw [hadd123, ← integral_const_mul]
    refine integral_mono_ae ((hg_Q1.sub hg_Q2).integrable_norm_pow (p := 4) (by norm_num))
      (((hi1.add hi2).add hi3).const_mul 27) (.of_forall fun p ↦ ?_)
    dsimp only
    have htri : ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ≤
        ‖g p.1 - φ p.1‖ + ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ +
          ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (g p.1) (φ p.1) (g (p.1 + Real.sqrt α • p.2))
      have h2 := norm_sub_le_norm_sub_add_norm_sub
        (φ p.1) (φ (p.1 + Real.sqrt α • p.2)) (g (p.1 + Real.sqrt α • p.2))
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (add_three_pow_four_le _ _ _)
  have hnn : 0 ≤ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hbound : 27 * ((∫ p, ‖g p.1 - φ p.1‖ ^ 4 ∂Q) +
      (∫ p, ‖φ p.1 - φ (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
      (∫ p, ‖φ (p.1 + Real.sqrt α • p.2) - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) < ε := by
    rw [heq1, heq3]
    have hcalc : 27 * (η + η + (3 / 2) * η) = (7 / 8) * ε := by dsimp [η]; ring
    linarith [hint_0_le, hα2, hα1, hcalc]
  exact hsum.trans_lt hbound


private lemma hasLaw_neg_normalMeans_zero {n : ℕ} (σ : ℝ) :
    HasLaw (fun z : Euc n ↦ -z) (normalMeansLaw 0 σ) (normalMeansLaw 0 σ) := by
  refine ⟨measurable_neg.aemeasurable, ?_⟩
  have hm := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : Euc n) (Matrix.PosSemidef.one.smul (sq_nonneg σ)) 0 (-1)
  simp only [zero_add, neg_one_smul, neg_sq] at hm
  rw [normalMeansLaw_def]; simpa using hm

/-- Zero covariance between `‖z‖²` and `⟪z, v⟫` under `normalMeansLaw 0 σ` by odd symmetry. -/
theorem cov_norm_sq_inner_normalMeans_zero {n : ℕ} (σ : ℝ) (v : Euc n) :
    cov[fun z : Euc n ↦ ‖z‖ ^ 2, fun z ↦ ⟪z, v⟫; normalMeansLaw 0 σ] = 0 := by
  let μ0 := normalMeansLaw (n := n) 0 σ
  have hmap := (hasLaw_neg_normalMeans_zero (n := n) σ).map_eq
  have h1 : MemLp (fun z : Euc n ↦ ‖z‖ ^ 2) 2 μ0 :=
    memLp_two_norm_sq_of_memLp_four (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have h2 : MemLp (fun z : Euc n ↦ ⟪z, v⟫) 2 μ0 :=
    ((innerSL ℝ v).comp_memLp' (IsGaussian.memLp_two_id (μ := μ0))).ae_eq
      (.of_forall fun z ↦ by simp [real_inner_comm])
  have hcov : cov[fun z : Euc n ↦ ‖z‖ ^ 2, fun z ↦ ⟪z, v⟫; μ0] =
      cov[fun z : Euc n ↦ ‖-z‖ ^ 2, fun z ↦ ⟪-z, v⟫; μ0] := by
    calc cov[fun z : Euc n ↦ ‖z‖ ^ 2, fun z ↦ ⟪z, v⟫; μ0]
      _ = cov[fun z : Euc n ↦ ‖z‖ ^ 2, fun z ↦ ⟪z, v⟫; μ0.map (fun z ↦ -z)] := by rw [hmap]
      _ = _ := covariance_map_fun (hmap ▸ h1.aestronglyMeasurable)
          (hmap ▸ h2.aestronglyMeasurable) measurable_neg.aemeasurable
  simp_rw [norm_neg, inner_neg_left] at hcov
  rw [covariance_fun_neg_right] at hcov; linarith

/-- Variance of `‖z‖ ^ 2` under `normalMeansLaw 0 σ` equals `2 * n * σ ^ 4`. -/
theorem variance_norm_sq_normalMeansLaw_zero {n : ℕ} (σ : ℝ) :
    Var[fun z : Euc n ↦ ‖z‖ ^ 2; normalMeansLaw 0 σ] = 2 * (n : ℝ) * σ ^ 4 := by
  let μ0 := normalMeansLaw (n := n) 0 σ
  have hmap : μ0 = (normalMeansLaw (n := n) 0 1).map (fun u ↦ σ • u) := by
    have hm := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Euc n) (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ))) 0 σ
    simp only [zero_add, smul_zero, one_pow, one_smul] at hm
    dsimp only [μ0]; rw [normalMeansLaw_def, normalMeansLaw_def]; simpa using hm.symm
  have hstd : normalMeansLaw (n := n) 0 1 = stdGaussian (Euc n) := by
    rw [normalMeansLaw_def, one_pow, one_smul]
    exact ProbabilityTheory.multivariateGaussian_zero_one
  have hv_map : Var[fun z : Euc n ↦ ‖z‖ ^ 2; μ0] =
      Var[fun u : Euc n ↦ σ ^ 2 * ‖u‖ ^ 2; stdGaussian (Euc n)] := by
    rw [hmap, hstd]
    have hvm := variance_map (μ := stdGaussian (Euc n))
      (X := fun z : Euc n ↦ ‖z‖ ^ 2) (Y := fun u : Euc n ↦ σ • u)
      (continuous_norm.pow 2).measurable.aemeasurable (measurable_const_smul σ).aemeasurable
    rw [hvm]; congr 1; ext u; simp [norm_smul, mul_pow, sq_abs]
  rw [hv_map, variance_const_mul, ProbabilityTheory.variance_norm_sq_stdGaussian, Fintype.card_fin]
  ring


end Papers.arxiv_2111_09447
