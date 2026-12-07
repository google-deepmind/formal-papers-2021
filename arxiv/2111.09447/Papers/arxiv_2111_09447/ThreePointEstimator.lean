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
public import Papers.arxiv_2111_09447.RiskDecomposition

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.Bias
import Papers.arxiv_2111_09447.SingleDrawAsymptotics
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Three-Point Coupled-Bootstrap Estimator and Reducible Variance

Defines `cbThreePointEstimator` corresponding to `\eqref{eq:cb_pred1}` (Remark 2 & Remark 8),
proves its unbiasedness for `elevatedRisk`, and establishes its reducible-variance asymptotic
`(4 σ² / (B α)) E‖g(Y)‖²` with unconditional `o(1 / (B α))` remainder and `O(1 / (B √α))`
remainder under `O(α²)` fourth-moment shift regularity, formalized under standard Lean axioms.

## Main declarations

- `cbThreePointEstimator`, `integral_cbThreePointEstimator_eq_elevatedRisk`,
  `isLittleO_reducibleVariance_cbThreePointEstimator`,
  `isBigO_reducibleVariance_cbThreePointEstimator_of_shift_fourthMoment`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 2.1
  (`\eqref{eq:cb_pred1}`) & Section 4.2 Remark 8.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix WithLp Set Asymptotics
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


/-- Alternative coupled-bootstrap estimator based on the three-point identity:
`(1 / B) ∑_b (‖Y^{†b} - g(Y^{*b})‖^2 + ‖Y^{*b}‖^2 - ‖Y^{†b}‖^2) - n * σ ^ 2 * (1 + α)`. -/
def cbThreePointEstimator {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * (∑ b : Fin B,
    (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 +
      ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2)) -
    (n : ℝ) * σ ^ 2 * (1 + α)

theorem cbThreePointEstimator_def {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    cbThreePointEstimator σ α Y ω g = fun x ↦
      (B : ℝ)⁻¹ * (∑ b : Fin B,
        (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 +
          ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2)) -
        (n : ℝ) * σ ^ 2 * (1 + α) := by rfl

@[simp, grind =]
theorem cbThreePointEstimator_apply {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    cbThreePointEstimator σ α Y ω g x =
      (B : ℝ)⁻¹ * (∑ b : Fin B,
        (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 +
          ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2)) -
        (n : ℝ) * σ ^ 2 * (1 + α) := by rfl

/-- Unbiasedness of `cbThreePointEstimator` for `elevatedRisk θ σ α g`. -/
theorem integral_cbThreePointEstimator_eq_elevatedRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ}
    (hα : 0 < α) (hB : 0 < B) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : ∀ b, IndepFun Y (ω b) P) (hg_meas : Measurable g)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, cbThreePointEstimator σ α Y ω g x ∂P = elevatedRisk θ σ α g := by
  have hω2 (b : Fin B) := (hω b).memLp IsGaussian.memLp_two_id
  have hU_sq (b : Fin B) : Integrable (fun x ↦ ‖bootstrapDraw α Y ω b x‖ ^ 2) P :=
    ((hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω b)).memLp
      IsGaussian.memLp_two_id).norm.integrable_sq
  have hW_sq (b : Fin B) : Integrable (fun x ↦ ‖coupledDraw α Y ω b x‖ ^ 2) P :=
    ((hasLaw_coupledDraw hα b hY (hω b) (hYω b)).memLp
      IsGaussian.memLp_two_id).norm.integrable_sq
  have hω_sq (b : Fin B) : Integrable (fun x ↦ ‖ω b x‖ ^ 2 / α) P :=
    (hω2 b).norm.integrable_sq.div_const α
  have hU_int (b : Fin B) :
      ∫ x, ‖bootstrapDraw α Y ω b x‖ ^ 2 ∂P = ‖θ‖ ^ 2 + (n : ℝ) * ((1 + α) * σ ^ 2) := by
    have hlaw := hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω b)
    have hcomp := hlaw.integral_comp (f := fun y : Euc n ↦ ‖y‖ ^ 2)
      IsGaussian.memLp_two_id.norm.integrable_sq.aestronglyMeasurable
    have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (elevatedNormalLaw θ σ α) IsGaussian.memLp_two_id 0
    have hm : ∫ y : Euc n, y ∂elevatedNormalLaw θ σ α = θ := by
      rw [elevatedNormalLaw_def, integral_id_multivariateGaussian]
    have hc : (TauCeti.covMatrix (elevatedNormalLaw θ σ α)).trace =
        (n : ℝ) * ((1 + α) * σ ^ 2) := by
      rw [elevatedNormalLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosSemidef.one.smul (mul_nonneg (by linarith) (sq_nonneg σ))),
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [sub_zero, hm, hc] at hvar; exact hcomp.trans hvar
  have hW_int (b : Fin B) :
      ∫ x, ‖coupledDraw α Y ω b x‖ ^ 2 ∂P = ‖θ‖ ^ 2 + (n : ℝ) * ((1 + α⁻¹) * σ ^ 2) := by
    have hlaw := hasLaw_coupledDraw hα b hY (hω b) (hYω b)
    have hcomp := hlaw.integral_comp (f := fun y : Euc n ↦ ‖y‖ ^ 2)
      IsGaussian.memLp_two_id.norm.integrable_sq.aestronglyMeasurable
    have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian θ (((1 + α⁻¹) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      IsGaussian.memLp_two_id 0
    have hm : ∫ y : Euc n, y ∂multivariateGaussian θ
        (((1 + α⁻¹) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = θ :=
      integral_id_multivariateGaussian
    have hc : (TauCeti.covMatrix (multivariateGaussian θ
        (((1 + α⁻¹) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))).trace =
        (n : ℝ) * ((1 + α⁻¹) * σ ^ 2) := by
      rw [TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosSemidef.one.smul (mul_nonneg (by positivity) (sq_nonneg σ))),
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [sub_zero, hm, hc] at hvar; exact hcomp.trans hvar
  have hω_int (b : Fin B) : ∫ x, ‖ω b x‖ ^ 2 / α ∂P = (n : ℝ) * σ ^ 2 / α := by
    have hcomp := (hω b).integral_comp (f := fun z : Euc n ↦ ‖z‖ ^ 2)
      IsGaussian.memLp_two_id.norm.integrable_sq.aestronglyMeasurable
    have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (normalMeansLaw (n := n) 0 σ) IsGaussian.memLp_two_id 0
    have hm : ∫ z : Euc n, z ∂normalMeansLaw 0 σ = 0 := by
      rw [normalMeansLaw_def, integral_id_multivariateGaussian]
    have hc : (TauCeti.covMatrix (normalMeansLaw (n := n) 0 σ)).trace = (n : ℝ) * σ ^ 2 := by
      rw [normalMeansLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)), Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [sub_zero, hm, norm_zero, zero_pow (OfNat.ofNat_ne_zero 2), zero_add, hc] at hvar
    rw [integral_div]; simp only [Function.comp_def] at hcomp; rw [hcomp, hvar]
  have hcb_diff (b : Fin B) : Integrable (fun x ↦
      ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) P :=
    (((integrable_cbEstimator_single_iff hα b hY (hω b) (hYω b) hg_meas).2 hg).add
      (integrable_const ((n : ℝ) * σ ^ 2))).congr (.of_forall fun _ ↦ by simp)
  have hcb_int : Integrable (cbEstimator σ α Y ω g) P :=
    ((integrable_finsetSum _ fun b _ ↦ hcb_diff b).const_mul _).sub (integrable_const _)
  have htail_int (b : Fin B) : Integrable (fun x ↦
      ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2 +
        ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α) P :=
    (((hU_sq b).sub (hW_sq b)).add (hω_sq b)).sub (integrable_const _)
  have htail_zero (b : Fin B) : ∫ x, (‖bootstrapDraw α Y ω b x‖ ^ 2 -
      ‖coupledDraw α Y ω b x‖ ^ 2 + ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α) ∂P = 0 := by
    have hs1 : ∫ x, (‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2 +
        ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α) ∂P =
        ∫ x, (‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2) ∂P +
          (∫ x, ‖ω b x‖ ^ 2 / α ∂P) - ∫ _, (n : ℝ) * σ ^ 2 * α ∂P := by
      have hsub := integral_sub (((hU_sq b).sub (hW_sq b)).add (hω_sq b))
        (integrable_const ((n : ℝ) * σ ^ 2 * α))
      have hadd := integral_add ((hU_sq b).sub (hW_sq b)) (hω_sq b)
      simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      exact hsub.trans (by rw [hadd])
    have hs2 : ∫ x, (‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2) ∂P =
        (∫ x, ‖bootstrapDraw α Y ω b x‖ ^ 2 ∂P) - ∫ x, ‖coupledDraw α Y ω b x‖ ^ 2 ∂P :=
      integral_sub (hU_sq b) (hW_sq b)
    rw [hs1, hs2, hU_int b, hW_int b, hω_int b, integral_const, probReal_univ, one_smul]
    field_simp [hα.ne']; ring
  have hsplit : cbThreePointEstimator σ α Y ω g = fun x ↦ cbEstimator σ α Y ω g x +
      (B : ℝ)⁻¹ * ∑ b : Fin B, (‖bootstrapDraw α Y ω b x‖ ^ 2 -
        ‖coupledDraw α Y ω b x‖ ^ 2 + ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α) := by
    ext x; rw [cbThreePointEstimator_apply, cbEstimator_apply]
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hsum : (B : ℝ)⁻¹ * ∑ b : Fin B,
        ((‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 - ‖ω b x‖ ^ 2 / α) +
          (‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2 +
            ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α)) =
        (B : ℝ)⁻¹ * ∑ b : Fin B, (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 +
          ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2) - (n : ℝ) * σ ^ 2 * α := by
      simp_rw [show ∀ b : Fin B, (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 -
          ‖ω b x‖ ^ 2 / α) + (‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2 +
          ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α) =
          (‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2 +
          ‖bootstrapDraw α Y ω b x‖ ^ 2 - ‖coupledDraw α Y ω b x‖ ^ 2) - (n : ℝ) * σ ^ 2 * α by
          intro b; ring]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      congr 1; field_simp [hB0]
    rw [Finset.sum_add_distrib, mul_add] at hsum; linarith
  rw [hsplit, integral_add hcb_int ((integrable_finsetSum _ fun b _ ↦ htail_int b).const_mul _),
    integral_cbEstimator_eq_elevatedRisk hα hB hY hω hYω hg_meas hg, integral_const_mul,
    integral_finsetSum _ fun b _ ↦ htail_int b]
  simp_rw [htail_zero, Finset.sum_const_zero, mul_zero, add_zero]

private lemma cbThreePoint_singleDraw_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (g : Euc n → Euc n)
    (y z : Euc n) :
    ‖(y - (Real.sqrt α)⁻¹ • z) - g (y + Real.sqrt α • z)‖ ^ 2 +
        ‖y + Real.sqrt α • z‖ ^ 2 - ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2 =
      (‖y - g (y + Real.sqrt α • z)‖ ^ 2 + α * ‖z‖ ^ 2 + 2 * Real.sqrt α * ⟪z, y⟫) -
        (2 / Real.sqrt α) * ⟪z, -g (y + Real.sqrt α • z)⟫ := by
  have h1 := cb_singleDraw_eq hα g y z
  have hU : ‖y + Real.sqrt α • z‖ ^ 2 =
      ‖y‖ ^ 2 + 2 * Real.sqrt α * ⟪z, y⟫ + α * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), mul_pow,
      Real.sq_sqrt hα.le, inner_smul_right, real_inner_comm y z]; ring
  have hW : ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2 =
      ‖y‖ ^ 2 - (2 / Real.sqrt α) * ⟪z, y⟫ + ‖z‖ ^ 2 / α := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α)),
      mul_pow, inv_pow, Real.sq_sqrt hα.le, inner_smul_right, real_inner_comm y z]; ring
  rw [inner_neg_right, inner_sub_right] at *; linarith

private lemma cbThreePoint_asymptotic_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mu := ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ
    ((fun α ↦ reducibleVariance P Y (cbThreePointEstimator σ α Y ω g) -
        (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    (((fun α ↦ ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      (fun α ↦ reducibleVariance P Y (cbThreePointEstimator σ α Y ω g) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu)
        =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α))) := by
  intro Q Mu
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_uniform_fourthMoment_bound hβ hg4
  have hg4_0 : MemLp g 4 μY := by
    dsimp only [μY]; rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hg4
  have hfst := hasLaw_fst_prod_nm θ σ
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q := memLp_fst_prod_nm θ σ
  have hp2 : MemLp (Prod.snd : Euc n × Euc n → Euc n) 4 Q := memLp_snd_prod_nm θ σ
  let δ₀ := min (β / 2) 1
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hβ) zero_lt_one
  let My4 := ∫ p : Euc n × Euc n, ‖p.1‖ ^ 4 ∂Q
  let Mz4 := ∫ p : Euc n × Euc n, ‖p.2‖ ^ 4 ∂Q
  let M_b := 3 * (M₀ + Mz4 + 4 * Real.sqrt Mz4 * Real.sqrt My4)
  have hMb_nn : 0 ≤ M_b := by
    have hy4 : 0 ≤ My4 := integral_nonneg fun _ ↦ by positivity
    have hz4 : 0 ≤ Mz4 := integral_nonneg fun _ ↦ by positivity
    positivity
  have hbound : ∀ α ∈ Set.Ioo 0 δ₀,
      |reducibleVariance P Y (cbThreePointEstimator σ α Y ω g) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤
        (B : ℝ)⁻¹ * (M_b + (4 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
          Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) *
            Real.sqrt (Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) +
          2 * Real.sqrt M_b * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
            (8 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) := by
    intro α hα
    have hα0 : 0 < α := hα.1
    have hα_β : α < β / 2 := hα.2.trans_le (min_le_left _ _)
    have hα_1 : α ≤ 1 := hα.2.le.trans (min_le_right _ _)
    have hgα := memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith)
      (by linarith) hg4
    have hgQ := (hasLaw_prod_bootstrap_local θ σ hα0.le).memLp_fun_comp hgα
    let b : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 +
      α * ‖p.2‖ ^ 2 + 2 * Real.sqrt α * ⟪p.2, p.1⟫
    have hsh_meas : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
      hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
    have hb_m : Measurable b :=
      (((measurable_fst.sub hsh_meas).norm.pow_const 2).add
        (((continuous_norm.pow 2).measurable.comp measurable_snd).const_mul α)).add
        ((measurable_inner_euc measurable_snd measurable_fst).const_mul _)
    have hb2 : MemLp b 2 Q :=
      ((memLp_two_norm_sq_of_memLp_four (hp1.sub hgQ)).add
        ((memLp_two_norm_sq_of_memLp_four hp2).const_mul α)).add
        ((memLp_inner_snd_of_memLp_four hp1).const_mul _)
    have hh_m : Measurable (fun p : Euc n × Euc n ↦ b p - (2 / Real.sqrt α) *
        ⟪p.2, -g p.1 + (g p.1 - g (p.1 + Real.sqrt α • p.2))⟫) :=
      hb_m.sub ((measurable_inner_euc measurable_snd
        ((hg_meas.comp measurable_fst).neg.add
          ((hg_meas.comp measurable_fst).sub hsh_meas))).const_mul _)
    have hh2 : MemLp (fun p : Euc n × Euc n ↦ b p - (2 / Real.sqrt α) *
        ⟪p.2, -g p.1 + (g p.1 - g (p.1 + Real.sqrt α • p.2))⟫) 2 Q :=
      hb2.sub ((memLp_inner_snd_of_memLp_four
        ((hfst.memLp_fun_comp hg4_0).neg.add ((hfst.memLp_fun_comp hg4_0).sub hgQ))).const_mul _)
    have hrep_fn : cbThreePointEstimator σ α Y ω g = fun x ↦ -(n : ℝ) * σ ^ 2 * (1 + α) +
        (B : ℝ)⁻¹ * ∑ b_i : Fin B, (b (Y x, ω b_i x) - (2 / Real.sqrt α) *
          ⟪ω b_i x, -g (Y x) + (g (Y x) - g (Y x + Real.sqrt α • ω b_i x))⟫) := by
      ext x; rw [cbThreePointEstimator_apply]
      have hpt (b_i : Fin B) :
          ‖coupledDraw α Y ω b_i x - g (bootstrapDraw α Y ω b_i x)‖ ^ 2 +
            ‖bootstrapDraw α Y ω b_i x‖ ^ 2 - ‖coupledDraw α Y ω b_i x‖ ^ 2 =
            b (Y x, ω b_i x) - (2 / Real.sqrt α) *
              ⟪ω b_i x, -g (Y x) + (g (Y x) - g (Y x + Real.sqrt α • ω b_i x))⟫ := by
        have h0 := cbThreePoint_singleDraw_eq hα0 g (Y x) (ω b_i x)
        simp only [coupledDraw_apply, bootstrapDraw_apply] at h0 ⊢
        rw [show -g (Y x) + (g (Y x) - g (Y x + Real.sqrt α • ω b_i x)) =
          -g (Y x + Real.sqrt α • ω b_i x) by abel]
        exact h0
      simp_rw [hpt]; ring
    have hred := reducibleVariance_avg_eq_inv_mul (c₀ := fun _ : Euc n ↦ -(n : ℝ) * σ ^ 2 * (1 + α))
      hB hY_meas hω_meas hY hω hYω hω_indep measurable_const (integrable_const _) hh_m hh2
    rw [← hrep_fn] at hred
    have hb_sq_bd : ∫ p, (b p) ^ 2 ∂Q ≤ M_b := by
      have h1 : Integrable (fun p : Euc n × Euc n ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4) Q :=
        (hp1.sub hgQ).integrable_norm_pow (p := 4) (by norm_num)
      have h3 : Integrable (fun p : Euc n × Euc n ↦ ‖p.2‖ ^ 4) Q :=
        hp2.integrable_norm_pow (p := 4) (by norm_num)
      have hf2 := memLp_two_norm_sq_of_memLp_four hp2
      have hf1 := memLp_two_norm_sq_of_memLp_four hp1
      have h4 : Integrable (fun p : Euc n × Euc n ↦ ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2) Q :=
        hf2.integrable_mul hf1
      have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hf2) (by simpa using hf1)
      have hn1 : ∫ p, ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ) ∂Q = Mz4 :=
        integral_congr_ae (.of_forall fun p ↦ by
          change ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ) = ‖p.2‖ ^ 4
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
      have hn2 : ∫ p, ‖‖p.1‖ ^ 2‖ ^ (2 : ℝ) ∂Q = My4 :=
        integral_congr_ae (.of_forall fun p ↦ by
          change ‖‖p.1‖ ^ 2‖ ^ (2 : ℝ) = ‖p.1‖ ^ 4
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
      rw [hn1, hn2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhold
      have h4_le : ∫ p, ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ∂Q ≤ Real.sqrt Mz4 * Real.sqrt My4 := by
        calc _ = ∫ p, ‖‖p.2‖ ^ 2‖ * ‖‖p.1‖ ^ 2‖ ∂Q := integral_congr_ae (.of_forall fun p ↦ by
              change ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 = ‖‖p.2‖ ^ 2‖ * ‖‖p.1‖ ^ 2‖
              rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)])
          _ ≤ _ := hhold
      have hdom : ∫ p, (b p) ^ 2 ∂Q ≤ 3 * ((∫ p, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
          (∫ p, ‖p.2‖ ^ 4 ∂Q) + 4 * ∫ p, ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ∂Q) := by
        have h13 : ∫ p : Euc n × Euc n,
            (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 + ‖p.2‖ ^ 4) ∂Q =
            (∫ p, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) + ∫ p, ‖p.2‖ ^ 4 ∂Q :=
          integral_add h1 h3
        have h134 : ∫ p : Euc n × Euc n,
            ((‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 + ‖p.2‖ ^ 4) +
              4 * (‖p.2‖ ^ 2 * ‖p.1‖ ^ 2)) ∂Q =
            (∫ p, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) + (∫ p, ‖p.2‖ ^ 4 ∂Q) +
              4 * ∫ p, ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 ∂Q := by
          rw [← h13, ← integral_const_mul 4]
          exact integral_add (h1.add h3) (h4.const_mul 4)
        rw [← h134, ← integral_const_mul 3]
        refine integral_mono_ae hb2.integrable_sq
          (((h1.add h3).add (h4.const_mul 4)).const_mul 3) (.of_forall fun p ↦ ?_)
        dsimp only [b]
        have hsq3 (u v w : ℝ) : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
          nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
        have ha : (α * ‖p.2‖ ^ 2) ^ 2 ≤ ‖p.2‖ ^ 4 := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hα0.le hα_1)
        have hc : (2 * Real.sqrt α * ⟪p.2, p.1⟫) ^ 2 ≤ 4 * (‖p.2‖ ^ 2 * ‖p.1‖ ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hα0.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
          have hcs := abs_le.mp (abs_real_inner_le_norm p.2 p.1)
          have hin : ⟪p.2, p.1⟫ ^ 2 ≤ ‖p.2‖ ^ 2 * ‖p.1‖ ^ 2 := by
            nlinarith [norm_nonneg p.2, norm_nonneg p.1]
          nlinarith [sq_nonneg ⟪p.2, p.1⟫, hα_1]
        have h00 := hsq3 (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2) (α * ‖p.2‖ ^ 2)
          (2 * Real.sqrt α * ⟪p.2, p.1⟫)
        have hp4 : (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2) ^ 2 =
            ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 := by ring
        linarith [h00, hp4, ha, hc]
      have hm0 := hM₀ α ⟨hα0.le, hα_β.le⟩
      dsimp only [M_b, Mz4]; linarith
    have hr := rvar_singleDraw_bound hB hα0 hb_m hb2 hb_sq_bd hg_meas.neg hg4_0.neg
      ((hg_meas.comp measurable_fst).sub hsh_meas) ((hfst.memLp_fun_comp hg4_0).sub hgQ) hred
    dsimp only [Mu, μY, μ0, Q]
    simpa only [Pi.neg_apply, norm_neg, Pi.sub_apply, Function.comp_apply] using hr
  have hmain := singleDraw_rvar_asymptotics hB hδ₀ hMb_nn
    (fun α _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) hbound
  exact ⟨hmain.1 (tendsto_integral_norm_sub_pow_four_zero hβ hg4),
    fun hs ↦ (hmain.2 hs).choose_spec.2.choose_spec.2.2⟩

/-- Unconditional reducible-variance asymptotic for `cbThreePointEstimator`: under `MemLp g 4`,
`RVar(CB3_α(g)) = (4 σ^2 / (B α)) E‖g(Y)‖^2 + o(1 / (B α))` as `α → 0⁺`. -/
theorem isLittleO_reducibleVariance_cbThreePointEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ}
    (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    (fun α ↦ reducibleVariance P Y (cbThreePointEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α)) :=
  (cbThreePoint_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4).1

/-- `O(1 / (B √α))` reducible-variance bound for `cbThreePointEstimator` under `O(α^2)`
fourth-moment shift regularity. -/
theorem isBigO_reducibleVariance_cbThreePointEstimator_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    (fun α ↦ reducibleVariance P Y (cbThreePointEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)) :=
  (cbThreePoint_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hg4).2 hshift


end Papers.arxiv_2111_09447
