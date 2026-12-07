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
import TauCeti.Probability.Independence.CondExp

/-!
# Exact-Mean Coupled-Bootstrap Variant and 1 / (B α²) Variance Scaling

Defines `cbExactMeanEstimator` using the exact variance adjustment `n σ² (1 + α⁻¹)` (Remark 8 /
Remark 2), proves its unbiasedness for `elevatedRisk`, computes its exact reducible variance
`2 n σ⁴ / (B α²) + (4 σ² / (B α)) E‖Y‖²` at `g = 0`, establishes the `1 / (B α²)` leading order
with `O(1 / (B α))` remainder under `O(α²)` fourth-moment shift regularity, and verifies that the
`2 n σ⁴ / (B α²)` scaling belongs to `reducibleVariance` rather than `irreducibleVariance`,
formalized under standard Lean axioms.

## Main declarations

- `cbExactMeanEstimator`, `integral_cbExactMeanEstimator_eq_elevatedRisk`,
  `reducibleVariance_cbExactMeanEstimator_zero`,
  `irreducibleVariance_cbExactMeanEstimator_zero_ne`,
  `isBigO_reducibleVariance_cbExactMeanEstimator_of_shift_fourthMoment`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 2.1
  Remark 2 & Section 4.2 Remark 8.

## Formalization Notes

- In Section 4.2 Remark 8 (`paper_revised_toarxiv.tex`, line 1037), the prose states that
  substituting the exact mean `nσ²(α - 1/α)` yields "irreducible variance
  `2nσ⁴/(Bα²) + O(1/(Bα))`"; the `2nσ⁴/(Bα²)` variance scaling actually belongs to
  `reducibleVariance` (`reducibleVariance_cbExactMeanEstimator_zero`), whereas
  `irreducibleVariance` is independent of `α` and `B`
  (`irreducibleVariance_cbExactMeanEstimator_zero_ne`).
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


/-- Coupled-bootstrap estimator using the exact variance adjustment `n * σ ^ 2 / α` in place of
the sample noise norm `‖ω b‖ ^ 2 / α`. -/
def cbExactMeanEstimator {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n)
    (g : Euc n → Euc n) (x : Ω) : ℝ :=
  (B : ℝ)⁻¹ * (∑ b : Fin B, ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) -
    (n : ℝ) * σ ^ 2 * (1 + α⁻¹)

theorem cbExactMeanEstimator_def {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    cbExactMeanEstimator σ α Y ω g = fun x ↦
      (B : ℝ)⁻¹ * (∑ b : Fin B, ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) -
        (n : ℝ) * σ ^ 2 * (1 + α⁻¹) := by rfl

@[simp, grind =]
theorem cbExactMeanEstimator_apply {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    cbExactMeanEstimator σ α Y ω g x =
      (B : ℝ)⁻¹ * (∑ b : Fin B, ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) -
        (n : ℝ) * σ ^ 2 * (1 + α⁻¹) := by rfl

/-- Unbiasedness of `cbExactMeanEstimator` for `elevatedRisk θ σ α g`. -/
theorem integral_cbExactMeanEstimator_eq_elevatedRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ}
    (hα : 0 < α) (hB : 0 < B) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : ∀ b, IndepFun Y (ω b) P) (hg_meas : Measurable g)
    (hg : MemLp g 2 (elevatedNormalLaw θ σ α)) :
    ∫ x, cbExactMeanEstimator σ α Y ω g x ∂P = elevatedRisk θ σ α g := by
  have hω_sq (b : Fin B) : Integrable (fun x ↦ ‖ω b x‖ ^ 2 / α) P :=
    ((hω b).memLp IsGaussian.memLp_two_id).norm.integrable_sq.div_const α
  have hω_int (b : Fin B) : ∫ x, ‖ω b x‖ ^ 2 / α ∂P = (n : ℝ) * σ ^ 2 / α := by
    have hcomp := (hω b).integral_comp (f := fun z : Euc n ↦ ‖z‖ ^ 2)
      IsGaussian.memLp_two_id.norm.integrable_sq.aestronglyMeasurable
    have hvar := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (normalMeansLaw (n := n) 0 σ) IsGaussian.memLp_two_id 0
    have hm : ∫ y : Euc n, y ∂normalMeansLaw 0 σ = 0 := by
      rw [normalMeansLaw_def, integral_id_multivariateGaussian]
    have hc : (TauCeti.covMatrix (normalMeansLaw (n := n) 0 σ)).trace = (n : ℝ) * σ ^ 2 := by
      rw [normalMeansLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosSemidef.one.smul (sq_nonneg σ)), Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [sub_zero, hm, norm_zero, zero_pow (OfNat.ofNat_ne_zero 2), zero_add, hc] at hvar
    rw [integral_div]; simp only [Function.comp_def] at hcomp; rw [hcomp, hvar]
  have hterm (b : Fin B) : Integrable
      (fun x ↦ ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) P :=
    (((hasLaw_coupledDraw hα b hY (hω b) (hYω b)).memLp IsGaussian.memLp_two_id).sub
      ((hasLaw_bootstrapDraw hα.le b hY (hω b) (hYω b)).memLp_fun_comp hg)).norm.integrable_sq
  have havg_int : Integrable (fun x ↦ (B : ℝ)⁻¹ *
      ∑ b : Fin B, ‖coupledDraw α Y ω b x - g (bootstrapDraw α Y ω b x)‖ ^ 2) P :=
    (integrable_finsetSum _ fun b _ ↦ hterm b).const_mul _
  have hcb_eq : cbExactMeanEstimator σ α Y ω g = fun x ↦ cbEstimator σ α Y ω g x +
      ((B : ℝ)⁻¹ * ∑ b : Fin B, ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α⁻¹) := by
    ext x; simp only [cbExactMeanEstimator_apply, cbEstimator_apply, Finset.sum_sub_distrib]
    ring
  have hdiff_int : Integrable
      (fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α⁻¹) P :=
    ((integrable_finsetSum _ fun b _ ↦ hω_sq b).const_mul _).sub (integrable_const _)
  have hcb_int : Integrable (cbEstimator σ α Y ω g) P := by
    have heq : cbEstimator σ α Y ω g = fun x ↦ cbExactMeanEstimator σ α Y ω g x -
        ((B : ℝ)⁻¹ * ∑ b : Fin B, ‖ω b x‖ ^ 2 / α - (n : ℝ) * σ ^ 2 * α⁻¹) := by
      ext x; rw [hcb_eq]; ring
    rw [heq]; exact (havg_int.sub (integrable_const _)).sub hdiff_int
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [hcb_eq, integral_add hcb_int hdiff_int,
    integral_cbEstimator_eq_elevatedRisk hα hB hY hω hYω hg_meas hg,
    integral_sub ((integrable_finsetSum _ fun b _ ↦ hω_sq b).const_mul _) (integrable_const _),
    integral_const_mul, integral_finsetSum _ fun b _ ↦ hω_sq b, integral_const, probReal_univ,
    one_smul]
  simp_rw [hω_int, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hB0, hα.ne']; ring

/-- Exact reducible variance of `cbExactMeanEstimator` at the null estimator `g = 0`:
`2 n σ^4 / (B α^2) + (4 σ^2 / (B α)) E‖Y‖^2`. -/
theorem reducibleVariance_cbExactMeanEstimator_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ α : ℝ} (hB : 0 < B)
    (hα : 0 < α) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} (hY_meas : Measurable Y)
    (hω_meas : ∀ b, Measurable (ω b)) (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P) (hYω : IndepFun Y (fun x b ↦ ω b x) P)
    (hω_indep : iIndepFun ω P) :
    reducibleVariance P Y (cbExactMeanEstimator σ α Y ω 0) =
      (2 * (n : ℝ) * σ ^ 4) / ((B : ℝ) * α ^ 2) +
        (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y‖ ^ 2 ∂normalMeansLaw θ σ := by
  let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
  let h : Euc n × Euc n → ℝ :=
    fun p ↦ ‖p.1‖ ^ 2 + (‖p.2‖ ^ 2 / α - (2 / Real.sqrt α) * ⟪p.2, p.1⟫)
  have hh_meas : Measurable h := (continuous_norm.pow 2).measurable.comp measurable_fst |>.add
    ((((continuous_norm.pow 2).measurable.comp measurable_snd).div_const α).sub
      ((measurable_inner_euc measurable_snd measurable_fst).const_mul _))
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q :=
    MeasureTheory.measurePreserving_fst.hasLaw.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have hp2 : MemLp (Prod.snd : Euc n × Euc n → Euc n) 4 Q :=
    MeasureTheory.measurePreserving_snd.hasLaw.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  have hh_L2 : MemLp h 2 Q := by
    refine (memLp_two_norm_sq_of_memLp_four hp1).add ?_
    have hw : MemLp (fun p : Euc n × Euc n ↦ ‖p.2‖ ^ 2 / α) 2 Q :=
      ((memLp_two_norm_sq_of_memLp_four hp2).const_mul α⁻¹).ae_eq
        (.of_forall fun p ↦ by simp [div_eq_inv_mul])
    exact hw.sub ((memLp_inner_snd_of_memLp_four hp1).const_mul _)
  have hrep_fn : cbExactMeanEstimator σ α Y ω 0 =
      fun x ↦ -(n : ℝ) * σ ^ 2 * (1 + α⁻¹) + (B : ℝ)⁻¹ * ∑ b : Fin B, h (Y x, ω b x) := by
    ext x; rw [cbExactMeanEstimator_apply]
    have hpt (b : Fin B) : ‖coupledDraw α Y ω b x - 0‖ ^ 2 = h (Y x, ω b x) := by
      have h0 := cb_singleDraw_eq hα (0 : Euc n → Euc n) (Y x) (ω b x)
      simp only [Pi.zero_apply, sub_zero, coupledDraw_apply] at h0 ⊢
      dsimp only [h] at ⊢; linarith
    have hsum : ∑ b : Fin B,
          ‖coupledDraw α Y ω b x - (0 : Euc n → Euc n) (bootstrapDraw α Y ω b x)‖ ^ 2 =
        ∑ b : Fin B, h (Y x, ω b x) := Finset.sum_congr rfl fun b _ ↦ by simpa using hpt b
    rw [hsum]; ring
  rw [hrep_fn, reducibleVariance_avg_eq_inv_mul (c₀ := fun _ : Euc n ↦ -(n : ℝ) * σ ^ 2 * (1 + α⁻¹))
    hB hY_meas hω_meas hY hω hYω hω_indep measurable_const (integrable_const _) hh_meas hh_L2]
  have h1 (y : Euc n) : Var[fun z : Euc n ↦ h (y, z); normalMeansLaw 0 σ] =
      2 * (n : ℝ) * σ ^ 4 / α ^ 2 + (4 * σ ^ 2 / α) * ‖y‖ ^ 2 := by
    let f1 : Euc n → ℝ := fun z ↦ ‖z‖ ^ 2 / α
    let f2 : Euc n → ℝ := fun z ↦ (2 / Real.sqrt α) * ⟪z, y⟫
    have hf1 : MemLp f1 2 (normalMeansLaw 0 σ) :=
      ((memLp_two_norm_sq_of_memLp_four
        (IsGaussian.memLp_id (normalMeansLaw (n := n) 0 σ) (4 : ℕ) (by simp))).const_mul α⁻¹).ae_eq
        (.of_forall fun z ↦ by simp [f1, div_eq_inv_mul])
    have hf2 : MemLp f2 2 (normalMeansLaw 0 σ) :=
      (((innerSL ℝ y).comp_memLp'
        (IsGaussian.memLp_two_id (μ := normalMeansLaw (n := n) 0 σ))).const_mul
        (2 / Real.sqrt α)).ae_eq (.of_forall fun z ↦ by simp [f2, real_inner_comm])
    have hfn : (fun z : Euc n ↦ h (y, z)) = fun z ↦ (f1 - f2) z + ‖y‖ ^ 2 := by
      ext z; simp [h, f1, f2]; ring
    rw [hfn, variance_add_const (hf1.sub hf2).aestronglyMeasurable,
      variance_sub hf1 hf2]
    have hv1 : Var[f1; normalMeansLaw 0 σ] = 2 * (n : ℝ) * σ ^ 4 / α ^ 2 := by
      dsimp only [f1]; simp_rw [div_eq_inv_mul]
      rw [variance_const_mul, variance_norm_sq_normalMeansLaw_zero]; ring
    have hv2 : Var[f2; normalMeansLaw 0 σ] = (4 * σ ^ 2 / α) * ‖y‖ ^ 2 := by
      dsimp only [f2]
      rw [variance_const_mul, variance_inner_normalMeansLaw_zero, div_pow, Real.sq_sqrt hα.le]
      ring
    have hc12 : cov[f1, f2; normalMeansLaw 0 σ] = 0 := by
      dsimp only [f1, f2]; simp_rw [div_eq_inv_mul]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        cov_norm_sq_inner_normalMeans_zero]; ring
    rw [hv1, hv2, hc12]; ring
  simp_rw [h1]
  have hint_y : Integrable (fun y : Euc n ↦ ‖y‖ ^ 2) (normalMeansLaw θ σ) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  rw [integral_add (integrable_const _) (hint_y.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  field_simp [hB0, hα.ne']

private lemma cbExactMean_singleDraw_bound {n : ℕ} {θ : Euc n} {σ α Mb K : ℝ} (hα0 : 0 < α)
    (hα_le : α ≤ 1) (hMb_nn : 0 ≤ Mb) (hK_nn : 0 ≤ K) {g : Euc n → Euc n}
    (hg_meas : Measurable g) (hg4_0 : MemLp g 4 (normalMeansLaw θ σ))
    (hgα : MemLp g 4 (elevatedNormalLaw θ σ α))
    (hMb : ∫ p : Euc n × Euc n, ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
      ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) ≤ Mb)
    (hD : ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
      ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ)) ≤ K * α ^ 2) :
    let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
    let Mu := ∫ y, ‖y - g y‖ ^ 2 ∂μY
    let Mz := Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0)
    let V0 : ℝ := 2 * (n : ℝ) * σ ^ 4
    let b : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
    let c : Euc n × Euc n → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, p.1 - g p.1⟫
    let d : Euc n × Euc n → ℝ :=
      fun p ↦ (2 / Real.sqrt α) * ⟪p.2, g p.1 - g (p.1 + Real.sqrt α • p.2)⟫
    let hcb : Euc n × Euc n → ℝ := fun p ↦ b p - (c p + d p)
    let w : Euc n × Euc n → ℝ := fun p ↦ ‖p.2‖ ^ 2 / α
    let r : Euc n × Euc n → ℝ := fun p ↦ b p - d p
    let C_cb := 4 * σ ^ 2 * Mu + Mb + 4 * Mz * Real.sqrt K +
      8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) +
      2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K)
    |2 * (∫ y, cov[fun z : Euc n ↦ w (y, z), fun z ↦ r (y, z); μ0] ∂μY) +
        (∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY)| ≤
      (C_cb + 4 * Real.sqrt V0 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K)) / α := by
  intro μY μ0 Mu Mz V0 b c d hcb w r C_cb
  let Q := μY.prod μ0
  have hfst := hasLaw_fst_prod_nm θ σ
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q := memLp_fst_prod_nm θ σ
  have hp2 : MemLp (Prod.snd : Euc n × Euc n → Euc n) 4 Q := memLp_snd_prod_nm θ σ
  have hgQ := (hasLaw_prod_bootstrap_local θ σ hα0.le).memLp_fun_comp hgα
  have hu₀ : MemLp (fun y : Euc n ↦ y - g y) 4 μY :=
    (IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0
  have hsh_m : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
    hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
  have hb_m : Measurable b := (measurable_fst.sub hsh_m).norm.pow_const 2
  have hd_m : Measurable d :=
    (measurable_inner_euc measurable_snd ((hg_meas.comp measurable_fst).sub hsh_m)).const_mul _
  have hw_m : Measurable w := ((continuous_norm.pow 2).measurable.comp measurable_snd).div_const _
  have hr_m : Measurable r := hb_m.sub hd_m
  have hδ4 : MemLp (fun p : Euc n × Euc n ↦ g p.1 - g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (hfst.memLp_fun_comp hg4_0).sub hgQ
  have hb2 : MemLp b 2 Q := memLp_two_norm_sq_of_memLp_four (hp1.sub hgQ)
  have hd2 : MemLp d 2 Q := (memLp_inner_snd_of_memLp_four hδ4).const_mul _
  have hw2 : MemLp w 2 Q := ((memLp_two_norm_sq_of_memLp_four hp2).const_mul α⁻¹).ae_eq
    (.of_forall fun p ↦ by simp [w, div_eq_inv_mul])
  have hr2 : MemLp r 2 Q := hb2.sub hd2
  have hsqD : Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) ≤
      Real.sqrt K * α :=
    (Real.sqrt_le_sqrt hD).trans_eq (by rw [Real.sqrt_mul hK_nn, Real.sqrt_sq hα0.le])
  have hMb_α : ∫ p, (b p) ^ 2 ∂Q ≤ Mb := by simpa only [b, ← pow_mul] using hMb
  have hcb_bd : |(∫ y, Var[fun z : Euc n ↦ b (y, z) -
      (2 / Real.sqrt α) * ⟪z, (y - g y) + (g y - g (y + Real.sqrt α • z))⟫; μ0] ∂μY) -
      (4 * σ ^ 2 / α) * Mu| ≤
      Mb + (4 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
        (8 / α) * Real.sqrt (σ ^ 2 * Mu) *
          Real.sqrt (Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) +
        2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
          (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) := by
    simpa only [Nat.cast_one, inv_one, one_mul, Pi.sub_apply, id_eq, Function.comp_apply] using
      rvar_singleDraw_bound (n := n) (B := 1) (θ := θ) (σ := σ) (α := α) (Mb := Mb)
        zero_lt_one hα0 hb_m hb2 hMb_α (measurable_id.sub hg_meas) hu₀
        ((hg_meas.comp measurable_fst).sub hsh_m) hδ4 (R := ∫ y, Var[fun z : Euc n ↦ b (y, z) -
          (2 / Real.sqrt α) * ⟪z, (y - g y) + (g y - g (y + Real.sqrt α • z))⟫; μ0] ∂μY)
        (by dsimp only [μY, μ0]; simp)
  have hsq_1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt hα_le
  have hmz_nn : 0 ≤ Mz := Real.sqrt_nonneg _
  have hsd_K : Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) ≤ Real.sqrt K :=
    hsqD.trans (mul_le_of_le_one_right (Real.sqrt_nonneg K) hα_le)
  have hcb_le : ∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY ≤ C_cb / α := by
    have h1 := (le_abs_self _).trans hcb_bd
    have hpt (y : Euc n) : (fun z : Euc n ↦ b (y, z) - (2 / Real.sqrt α) *
        ⟪z, (y - g y) + (g y - g (y + Real.sqrt α • z))⟫) = fun z ↦ hcb (y, z) := by
      ext z; rw [inner_add_right, mul_add]
    simp_rw [hpt] at h1
    have h4 : α * ((4 / α) * Mz *
        Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) ≤ 4 * Mz * Real.sqrt K := by
      rw [show α * ((4 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) =
        4 * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) by
          field_simp [hα0.ne']]
      exact mul_le_mul_of_nonneg_left hsd_K (by positivity)
    have h8 : α * ((8 / α) * Real.sqrt (σ ^ 2 * Mu) *
        Real.sqrt (Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) ≤
        8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) := by
      rw [show α * ((8 / α) * Real.sqrt (σ ^ 2 * Mu) *
          Real.sqrt (Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) =
        8 * Real.sqrt (σ ^ 2 * Mu) *
          Real.sqrt (Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) by
          field_simp [hα0.ne']]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsd_K hmz_nn))
        (by positivity)
    have hr : α * (2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
          (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) ≤
        2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) := by
      have hα_sqrt : α * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
          (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) ≤
          Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) := by
        calc _ = Real.sqrt α * (Real.sqrt α * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
                (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) := by
                rw [← mul_assoc, Real.mul_self_sqrt hα0.le]
          _ = Real.sqrt α * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz *
                Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) := by
                rw [← Real.sqrt_mul hα0.le]; congr 2; field_simp [hα0.ne']
          _ ≤ 1 * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) :=
                mul_le_mul hsq_1 (Real.sqrt_le_sqrt (by nlinarith [hsd_K, hmz_nn]))
                  (Real.sqrt_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc α * (2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
              (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)))
          = 2 * Real.sqrt Mb * (α * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
              (8 / α) * Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) := by
              ring
        _ ≤ 2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K) :=
              mul_le_mul_of_nonneg_left hα_sqrt (by positivity)
    have hmul : α * (∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY) ≤ C_cb := by
      have h_b1 : α * Mb ≤ Mb := mul_le_of_le_one_left hMb_nn hα_le
      have h_mu : α * ((4 * σ ^ 2 / α) * Mu) = 4 * σ ^ 2 * Mu := by field_simp [hα0.ne']
      have h1_mul := mul_le_mul_of_nonneg_left h1 hα0.le
      rw [mul_sub, mul_add, mul_add, mul_add] at h1_mul
      dsimp only [C_cb]; linarith [h1_mul, h_b1, h4, h8, hr, h_mu]
    exact (le_div_iff₀ hα0).mpr (by simpa only [mul_comm] using hmul)
  have hd2_le : ∫ p, (d p) ^ 2 ∂Q ≤ (4 / α) * Mz * (Real.sqrt K * α) := by
    have hf1 := memLp_two_norm_sq_of_memLp_four hp2
    have hf2 := memLp_two_norm_sq_of_memLp_four hδ4
    have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hf1) (by simpa using hf2)
    have hn1 : ∫ p, ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ) ∂Q = ∫ z : Euc n, ‖z‖ ^ 4 ∂μ0 := by
      have heq : (fun p : Euc n × Euc n ↦ ‖‖p.2‖ ^ 2‖ ^ (2 : ℝ)) = fun p ↦ ‖p.2‖ ^ 4 := by
        ext p; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring
      rw [heq]
      exact MeasureTheory.measurePreserving_snd.hasLaw.integral_comp (f := fun z : Euc n ↦ ‖z‖ ^ 4)
        ((IsGaussian.memLp_id μ0 (4 : ℕ) (by simp)).integrable_norm_pow
          (p := 4) (by norm_num)).aestronglyMeasurable
    have hn2 : ∫ p, ‖‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2‖ ^ (2 : ℝ) ∂Q =
        ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q :=
      integral_congr_ae (.of_forall fun p ↦ by
        change ‖‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2‖ ^ (2 : ℝ) =
          ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]; ring)
    rw [hn1, hn2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhold
    have hbd1 : ∫ p, (d p) ^ 2 ∂Q ≤
        (4 / α) * (Mz * Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) := by
      have hpt_le : ∫ p, (d p) ^ 2 ∂Q ≤
          ∫ p, (4 / α) * (‖‖p.2‖ ^ 2‖ * ‖‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2‖) ∂Q := by
        refine integral_mono_ae hd2.integrable_sq
          ((hf1.norm.integrable_mul hf2.norm).const_mul (4 / α)) (.of_forall fun p ↦ ?_)
        dsimp only [d]
        rw [mul_pow, div_pow, Real.sq_sqrt hα0.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
          Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hα0.le)
        have hcs := abs_le.mp (abs_real_inner_le_norm p.2 (g p.1 - g (p.1 + Real.sqrt α • p.2)))
        nlinarith [norm_nonneg p.2, norm_nonneg (g p.1 - g (p.1 + Real.sqrt α • p.2))]
      refine hpt_le.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hhold (by positivity)
    rw [mul_assoc]
    exact hbd1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqD (Real.sqrt_nonneg _)) (by positivity))
  have hvr_le : ∫ y, Var[fun z : Euc n ↦ r (y, z); μ0] ∂μY ≤ 2 * (Mb + 4 * Mz * Real.sqrt K) := by
    have hr_sq : ∫ p, (r p) ^ 2 ∂Q ≤ 2 * ((∫ p, (b p) ^ 2 ∂Q) + ∫ p, (d p) ^ 2 ∂Q) := by
      rw [← integral_add hb2.integrable_sq hd2.integrable_sq, ← integral_const_mul]
      refine integral_mono_ae hr2.integrable_sq
        ((hb2.integrable_sq.add hd2.integrable_sq).const_mul 2) (.of_forall fun p ↦ ?_)
      dsimp only [r]; nlinarith [sq_nonneg (b p + d p)]
    have h4mz : ∫ p, (d p) ^ 2 ∂Q ≤ 4 * Mz * Real.sqrt K :=
      hd2_le.trans_eq (by field_simp [hα0.ne'])
    have hvr := (integrable_and_integral_var_snd_le hr_m hr2).2.trans hr_sq
    linarith [hMb_α, h4mz]
  have hvw_eq : ∫ y, Var[fun z : Euc n ↦ w (y, z); μ0] ∂μY = V0 / α ^ 2 := by
    have hpt (y : Euc n) : Var[fun z : Euc n ↦ w (y, z); μ0] = V0 / α ^ 2 := by
      dsimp only [w, V0]; simp_rw [div_eq_inv_mul]
      rw [variance_const_mul, variance_norm_sq_normalMeansLaw_zero]; ring
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hcov_wr := integrable_and_abs_integral_cov_snd_le hw_m hr_m hw2 hr2
  have hcov_bd : 2 * |∫ y, cov[fun z : Euc n ↦ w (y, z), fun z ↦ r (y, z); μ0] ∂μY| ≤
      (4 * Real.sqrt V0 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K)) / α := by
    have hsqV : Real.sqrt (∫ y, Var[fun z : Euc n ↦ w (y, z); μ0] ∂μY) = Real.sqrt V0 / α := by
      rw [hvw_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hα0.le]
    have h1 := (mul_le_mul_of_nonneg_left hcov_wr.2 zero_le_two).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq hsqV)
        (Real.sqrt_le_sqrt hvr_le) (Real.sqrt_nonneg _) (by positivity)) zero_le_two)
    have hsq2 : Real.sqrt (2 * (Mb + 4 * Mz * Real.sqrt K)) ≤
        2 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K) := by
      have h2_le : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      rw [Real.sqrt_mul zero_le_two]; exact mul_le_mul_of_nonneg_right h2_le (Real.sqrt_nonneg _)
    calc _ ≤ 2 * ((Real.sqrt V0 / α) * Real.sqrt (2 * (Mb + 4 * Mz * Real.sqrt K))) := h1
      _ ≤ 2 * ((Real.sqrt V0 / α) * (2 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K))) := by gcongr
      _ = (4 * Real.sqrt V0 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K)) / α := by ring
  have hvh_nn : 0 ≤ ∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY :=
    integral_nonneg fun _ ↦ variance_nonneg _ _
  have hab := abs_add_le (2 * (∫ y, cov[fun z : Euc n ↦ w (y, z), fun z ↦ r (y, z); μ0] ∂μY))
    (∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY)
  rw [abs_mul, abs_of_nonneg hvh_nn, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two] at hab
  rw [add_div]; linarith

/-- Reducible variance of `cbExactMeanEstimator` has leading order `2 n σ^4 / (B α^2)` with
`O(1 / (B α))` remainder under `O(α^2)` fourth-moment shift regularity. -/
theorem isBigO_reducibleVariance_cbExactMeanEstimator_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    (fun α ↦ reducibleVariance P Y (cbExactMeanEstimator σ α Y ω g) -
      (2 * (n : ℝ) * σ ^ 4) / ((B : ℝ) * α ^ 2)) =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α)) := by
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ; let Q := μY.prod μ0
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_uniform_fourthMoment_bound hβ hg4
  have hg4_0 : MemLp g 4 μY := by
    dsimp only [μY]; rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hg4
  have hu₀ : MemLp (fun y : Euc n ↦ y - g y) 4 μY :=
    (IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0
  let Mu := ∫ y, ‖y - g y‖ ^ 2 ∂μY
  let Mz := Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0)
  obtain ⟨K₀, hK₀_ev⟩ := hshift.bound
  let K := max K₀ 0
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hK₀_ev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hK₀_ev
  let δ := min (min (β / 2) δ₂) 1
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hβ) hδ₂_pos) zero_lt_one
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let V0 : ℝ := 2 * (n : ℝ) * σ ^ 4
  let C_cb := 4 * σ ^ 2 * Mu + Mb + 4 * Mz * Real.sqrt K +
    8 * Real.sqrt (σ ^ 2 * Mu) * Real.sqrt (Mz * Real.sqrt K) +
    2 * Real.sqrt Mb * Real.sqrt (8 * σ ^ 2 * Mu + 8 * Mz * Real.sqrt K)
  let C := C_cb + 4 * Real.sqrt V0 * Real.sqrt (Mb + 4 * Mz * Real.sqrt K)
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with α hα
  have hα0 : 0 < α := hα.1
  have hα_β : α < β / 2 := hα.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα_δ₂ : α < δ₂ := hα.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hα_1 : α ≤ 1 := hα.2.le.trans (min_le_right _ _)
  have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
    memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith) (by linarith) hg4
  have hfst := hasLaw_fst_prod_nm θ σ
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q := memLp_fst_prod_nm θ σ
  have hp2 : MemLp (Prod.snd : Euc n × Euc n → Euc n) 4 Q := memLp_snd_prod_nm θ σ
  have hgQ := (hasLaw_prod_bootstrap_local θ σ hα0.le).memLp_fun_comp hgα
  let b : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
  let c : Euc n × Euc n → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, p.1 - g p.1⟫
  let d : Euc n × Euc n → ℝ :=
    fun p ↦ (2 / Real.sqrt α) * ⟪p.2, g p.1 - g (p.1 + Real.sqrt α • p.2)⟫
  let w : Euc n × Euc n → ℝ := fun p ↦ ‖p.2‖ ^ 2 / α
  let r : Euc n × Euc n → ℝ := fun p ↦ b p - d p
  let hcb : Euc n × Euc n → ℝ := fun p ↦ b p - (c p + d p)
  have hsh_meas : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
    hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
  have hb_m : Measurable b := (measurable_fst.sub hsh_meas).norm.pow_const 2
  have hc_m : Measurable c := (measurable_inner_euc measurable_snd
    (measurable_fst.sub (hg_meas.comp measurable_fst))).const_mul _
  have hd_m : Measurable d :=
    (measurable_inner_euc measurable_snd ((hg_meas.comp measurable_fst).sub hsh_meas)).const_mul _
  have hw_m : Measurable w := ((continuous_norm.pow 2).measurable.comp measurable_snd).div_const _
  have hr_m : Measurable r := hb_m.sub hd_m
  have hcb_m : Measurable hcb := hb_m.sub (hc_m.add hd_m)
  have hδ4 : MemLp (fun p : Euc n × Euc n ↦ g p.1 - g (p.1 + Real.sqrt α • p.2)) 4 Q :=
    (hfst.memLp_fun_comp hg4_0).sub hgQ
  have hb2 : MemLp b 2 Q := memLp_two_norm_sq_of_memLp_four (hp1.sub hgQ)
  have hc2 : MemLp c 2 Q := (memLp_inner_snd_of_memLp_four (hfst.memLp_fun_comp hu₀)).const_mul _
  have hd2 : MemLp d 2 Q := (memLp_inner_snd_of_memLp_four hδ4).const_mul _
  have hw2 : MemLp w 2 Q := ((memLp_two_norm_sq_of_memLp_four hp2).const_mul α⁻¹).ae_eq
    (.of_forall fun p ↦ by simp [w, div_eq_inv_mul])
  have hr2 : MemLp r 2 Q := hb2.sub hd2
  have hcb2 : MemLp hcb 2 Q := hb2.sub (hc2.add hd2)
  have hex_eq : cbExactMeanEstimator σ α Y ω g = fun x ↦ -(n : ℝ) * σ ^ 2 * (1 + α⁻¹) +
      (B : ℝ)⁻¹ * ∑ b_i : Fin B, (w (Y x, ω b_i x) + hcb (Y x, ω b_i x)) := by
    ext x; rw [cbExactMeanEstimator_apply]
    have hpt (b_i : Fin B) : ‖coupledDraw α Y ω b_i x - g (bootstrapDraw α Y ω b_i x)‖ ^ 2 =
        w (Y x, ω b_i x) + hcb (Y x, ω b_i x) := by
      have h0 := cb_singleDraw_eq hα0 g (Y x) (ω b_i x)
      simp only [coupledDraw_apply, bootstrapDraw_apply] at h0 ⊢
      dsimp only [w, hcb, b, c, d]
      have hin : ⟪ω b_i x, Y x - g (Y x + Real.sqrt α • ω b_i x)⟫ =
          ⟪ω b_i x, Y x - g (Y x)⟫ + ⟪ω b_i x, g (Y x) - g (Y x + Real.sqrt α • ω b_i x)⟫ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      rw [hin] at h0; linarith
    simp_rw [hpt]; ring
  have hred := reducibleVariance_avg_eq_inv_mul (c₀ := fun _ : Euc n ↦ -(n : ℝ) * σ ^ 2 * (1 + α⁻¹))
    hB hY_meas hω_meas hY hω hYω hω_indep measurable_const (integrable_const _)
    (h := fun p ↦ w p + hcb p) (hw_m.add hcb_m) (hw2.add hcb2)
  rw [← hex_eq] at hred
  have hvw := integrable_and_integral_var_snd_le hw_m hw2
  have hvh := integrable_and_integral_var_snd_le hcb_m hcb2
  have hcov_wh := integrable_and_abs_integral_cov_snd_le hw_m hcb_m hw2 hcb2
  have hcov_wc : ∀ y : Euc n, cov[fun z : Euc n ↦ w (y, z), fun z ↦ c (y, z); μ0] = 0 :=
    fun y ↦ by
      dsimp only [w, c]; simp_rw [div_eq_inv_mul]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        cov_norm_sq_inner_normalMeans_zero]; ring
  have hcov_wr_ae : (fun y ↦ cov[fun z : Euc n ↦ w (y, z), fun z ↦ hcb (y, z); μ0]) =ᵐ[μY]
      fun y ↦ cov[fun z : Euc n ↦ w (y, z), fun z ↦ r (y, z); μ0] := by
    filter_upwards [hw2.integrable_sq.prod_right_ae, hr2.integrable_sq.prod_right_ae,
      hc2.integrable_sq.prod_right_ae] with y hwy hry hcy
    have hm_w : MemLp (fun z : Euc n ↦ w (y, z)) 2 μ0 :=
      (memLp_two_iff_integrable_sq
        (hw_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hwy
    have hm_r : MemLp (fun z : Euc n ↦ r (y, z)) 2 μ0 :=
      (memLp_two_iff_integrable_sq
        (hr_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hry
    have hm_c : MemLp (fun z : Euc n ↦ c (y, z)) 2 μ0 :=
      (memLp_two_iff_integrable_sq
        (hc_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hcy
    have hsub_fn : (fun z : Euc n ↦ hcb (y, z)) = fun z ↦ r (y, z) - c (y, z) := by
      ext z; dsimp [hcb, r]; ring
    rw [hsub_fn, covariance_fun_sub_right hm_w hm_r hm_c, hcov_wc y, sub_zero]
  have hvw_eq : ∫ y, Var[fun z : Euc n ↦ w (y, z); μ0] ∂μY = V0 / α ^ 2 := by
    have hpt (y : Euc n) : Var[fun z : Euc n ↦ w (y, z); μ0] = V0 / α ^ 2 := by
      dsimp only [w, V0]; simp_rw [div_eq_inv_mul]
      rw [variance_const_mul, variance_norm_sq_normalMeansLaw_zero]; ring
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have hsplit : reducibleVariance P Y (cbExactMeanEstimator σ α Y ω g) - V0 / ((B : ℝ) * α ^ 2) =
      (B : ℝ)⁻¹ * (2 * (∫ y, cov[fun z : Euc n ↦ w (y, z), fun z ↦ r (y, z); μ0] ∂μY) +
        (∫ y, Var[fun z : Euc n ↦ hcb (y, z); μ0] ∂μY)) := by
    have hae : (fun y ↦ Var[fun z : Euc n ↦ w (y, z) + hcb (y, z); μ0]) =ᵐ[μY] fun y ↦
        (Var[fun z : Euc n ↦ w (y, z); μ0] +
          2 * cov[fun z : Euc n ↦ w (y, z), fun z ↦ hcb (y, z); μ0]) +
          Var[fun z : Euc n ↦ hcb (y, z); μ0] := by
      filter_upwards [hw2.integrable_sq.prod_right_ae, hcb2.integrable_sq.prod_right_ae]
        with y h1 h2
      exact variance_fun_add
        ((memLp_two_iff_integrable_sq
          (hw_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h1)
        ((memLp_two_iff_integrable_sq
          (hcb_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr h2)
    rw [hred, integral_congr_ae hae]
    have h12 : Integrable (fun y ↦ Var[fun z : Euc n ↦ w (y, z); μ0] +
        2 * cov[fun z : Euc n ↦ w (y, z), fun z ↦ hcb (y, z); μ0]) μY :=
      hvw.1.add (hcov_wh.1.const_mul 2)
    rw [integral_add h12 hvh.1, integral_add hvw.1 (hcov_wh.1.const_mul 2), integral_const_mul,
      integral_congr_ae hcov_wr_ae, hvw_eq,
      show V0 / ((B : ℝ) * α ^ 2) = (B : ℝ)⁻¹ * (V0 / α ^ 2) by field_simp [hB_pos.ne', hα0.ne']]
    ring
  have hD_le : ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q ≤ K * α ^ 2 := by
    have hk := hδ₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hα0]; exact hα_δ₂) hα0
    have hnn : 0 ≤ ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q :=
      integral_nonneg fun _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg α)] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg α))
  have htri := cbExactMean_singleDraw_bound hα0 hα_1 hMb_nn (le_max_right _ _) hg_meas hg4_0 hgα
    (hMb α ⟨hα0.le, hα_β.le⟩) hD_le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((B : ℝ) * α))]
  change |reducibleVariance P Y (cbExactMeanEstimator σ α Y ω g) - V0 / ((B : ℝ) * α ^ 2)| ≤ _
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
  calc _ ≤ (B : ℝ)⁻¹ * (C / α) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hB_pos.le)
    _ = C * (1 / ((B : ℝ) * α)) := by field_simp [hB_pos.ne', hα0.ne']

/-- Erratum witness for Section 4.2 Remark 8 (`paper_revised_toarxiv.tex`, line 1037):
at `n = 2`, `θ = 0`, `σ = 1`, `B = 1`, `α = 1 / 2`, `g = 0`, the exact-mean coupled bootstrap
estimator satisfies `irreducibleVariance = 4` (independent of `α` and `B`) whereas
`2 n σ⁴ / (B α²) = 16` and `reducibleVariance = 32` (`reducibleVariance_cbExactMeanEstimator_zero`),
confirming the `2 n σ⁴ / (B α²)` term is reducible rather than irreducible variance. -/
theorem irreducibleVariance_cbExactMeanEstimator_zero_ne :
    let P := canonicalMeasure (0 : Euc 2) 1 1
    let Y : CanonicalSpace 2 1 → Euc 2 := canonicalY
    let ω : Fin 1 → CanonicalSpace 2 1 → Euc 2 := canonicalNoise
    irreducibleVariance P Y (cbExactMeanEstimator 1 (1 / 2) Y ω 0) = 4 ∧
      reducibleVariance P Y (cbExactMeanEstimator 1 (1 / 2) Y ω 0) = 32 ∧
      irreducibleVariance P Y (cbExactMeanEstimator 1 (1 / 2) Y ω 0) ≠
        (2 * (2 : ℝ) * (1 : ℝ) ^ 4) / ((1 : ℝ) * ((1 / 2 : ℝ) ^ 2)) := by
  intro P Y ω
  let α : ℝ := 1 / 2
  have hα : 0 < α := by norm_num
  have hY_meas : Measurable Y := measurable_fst
  have hω_meas : ∀ b : Fin 1, Measurable (ω b) := fun b ↦
    (measurable_pi_apply b).comp measurable_snd
  have hY := hasLaw_canonicalY (0 : Euc 2) 1 1
  have hω : ∀ b : Fin 1, HasLaw (ω b) (normalMeansLaw 0 1) P := hasLaw_canonicalNoise (0 : Euc 2) 1
  have hYω := indepFun_canonicalY_canonicalNoise_pi (0 : Euc 2) 1 1
  have hω_indep := iIndepFun_canonicalNoise (0 : Euc 2) 1 1
  let f : Euc 2 × (Fin 1 → Euc 2) → ℝ :=
    fun p ↦ ‖p.1 - (Real.sqrt α)⁻¹ • p.2 0‖ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hW4 : MemLp (fun x ↦ Y x - (Real.sqrt α)⁻¹ • ω 0 x) 2 P :=
    (hY.memLp IsGaussian.memLp_two_id).sub
      (((hω 0).memLp IsGaussian.memLp_two_id).const_smul (Real.sqrt α)⁻¹)
  have hf_int : Integrable (fun x ↦ f (Y x, fun b ↦ ω b x)) P := by
    simpa only [f] using hW4.norm.integrable_sq
  have hW_map : P.map (fun x b ↦ ω b x) = Measure.pi fun _ : Fin 1 ↦ normalMeansLaw 0 1 := by
    rw [hω_indep.map_fun_eq_pi_map fun b ↦ (hω b).aemeasurable]
    congr 1; ext b : 1; exact (hω b).map_eq
  have hce_f := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (m := MeasurableSpace.comap Y inferInstance) hY_meas.comap_le (comap_measurable Y)
    (Measurable.of_eval hω_meas) hYω.symm hf_meas.stronglyMeasurable hf_int
  rw [hW_map] at hce_f
  have hint_eval (y : Euc 2) :
      ∫ w : Fin 1 → Euc 2, ‖y - (Real.sqrt α)⁻¹ • w 0‖ ^ 2
          ∂(Measure.pi fun _ : Fin 1 ↦ normalMeansLaw (n := 2) 0 1) =
        ‖y‖ ^ 2 + 4 := by
    have hcomp := (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 1 ↦ normalMeansLaw (n := 2) 0 1) 0).hasLaw.integral_comp
      (f := fun z : Euc 2 ↦ ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2)
      (by fun_prop : Measurable fun z : Euc 2 ↦ ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2).aestronglyMeasurable
    change ∫ w : Fin 1 → Euc 2,
        ((fun z : Euc 2 ↦ ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2) ∘ Function.eval 0) w ∂_ = _
    rw [hcomp]
    let μ0 := normalMeansLaw (n := 2) 0 1
    have hz2 : MemLp (fun z : Euc 2 ↦ z) 2 μ0 := IsGaussian.memLp_two_id
    have hmean : ∫ z : Euc 2, z ∂μ0 = 0 := by
      rw [show μ0 = normalMeansLaw 0 1 from rfl, normalMeansLaw_def,
        integral_id_multivariateGaussian]
    have hinner_int : Integrable (fun z : Euc 2 ↦ ⟪z, y⟫) μ0 :=
      ((innerSL ℝ y).integrable_comp (hz2.integrable one_le_two)).congr
        (.of_forall fun z ↦ by simp [real_inner_comm])
    have hinner_0 : ∫ z : Euc 2, ⟪z, y⟫ ∂μ0 = 0 := by
      rw [show (fun z : Euc 2 ↦ ⟪z, y⟫) = fun z ↦ innerSL ℝ y z from
          funext fun z ↦ by simp [real_inner_comm],
        (innerSL ℝ y).integral_comp_comm (hz2.integrable one_le_two), hmean, map_zero]
    have hnorm_sq : ∫ z : Euc 2, ‖z‖ ^ 2 ∂μ0 = 2 := by
      have hv := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        μ0 hz2 0
      simp only [sub_zero, hmean, norm_zero, zero_pow (OfNat.ofNat_ne_zero 2), zero_add] at hv
      rw [show μ0 = normalMeansLaw 0 1 from rfl, normalMeansLaw_def,
        TauCeti.Probability.covMatrix_multivariateGaussian 0
          (Matrix.PosSemidef.one.smul (sq_nonneg 1))] at hv
      simp only [one_pow, one_smul, Matrix.trace_one, Fintype.card_fin] at hv
      change ∫ x : Euc 2, ‖x‖ ^ 2 ∂normalMeansLaw 0 1 = 2
      rw [normalMeansLaw_def]; simp only [one_pow, one_smul]; exact hv
    have hpt (z : Euc 2) : ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2 =
        (‖y‖ ^ 2 - 2 * (Real.sqrt α)⁻¹ * ⟪z, y⟫) + 2 * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α)),
        inner_smul_right, real_inner_comm y z, mul_pow, inv_pow, Real.sq_sqrt hα.le,
        show α = 1 / 2 by rfl]
      ring
    change ∫ z : Euc 2, ‖y - (Real.sqrt α)⁻¹ • z‖ ^ 2 ∂μ0 = ‖y‖ ^ 2 + 4
    rw [integral_congr_ae (.of_forall hpt),
      integral_add (f := fun z ↦ ‖y‖ ^ 2 - 2 * (Real.sqrt α)⁻¹ * ⟪z, y⟫)
        (g := fun z ↦ 2 * ‖z‖ ^ 2) ((integrable_const _).sub (hinner_int.const_mul _))
        (hz2.norm.integrable_sq.const_mul _),
      integral_sub (f := fun _ ↦ ‖y‖ ^ 2) (g := fun z ↦ 2 * (Real.sqrt α)⁻¹ * ⟪z, y⟫)
        (integrable_const _) (hinner_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hinner_0, hnorm_sq]
    ring
  have hcb_eq : cbExactMeanEstimator 1 α Y ω 0 =
      (fun x ↦ f (Y x, fun b ↦ ω b x)) - fun _ ↦ (6 : ℝ) := by
    ext x
    rw [cbExactMeanEstimator_apply, Fin.sum_univ_one]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Nat.cast_one, inv_one, one_mul, f,
      coupledDraw_apply, Nat.cast_ofNat, one_pow, mul_one, show α = 1 / 2 by rfl]
    norm_num
  have hce_cb : ProbabilityTheory.condExpGiven Y (cbExactMeanEstimator 1 α Y ω 0) P =ᵐ[P]
      fun x ↦ ‖Y x‖ ^ 2 - 2 := by
    rw [ProbabilityTheory.condExpGiven_def, hcb_eq]
    filter_upwards [MeasureTheory.condExp_sub hf_int (integrable_const (6 : ℝ))
        (MeasurableSpace.comap Y inferInstance), hce_f] with x hsub hf
    change P[(fun x ↦ f (Y x, fun b ↦ ω b x)) - fun _ ↦ (6 : ℝ) |
        MeasurableSpace.comap Y inferInstance] x = ‖Y x‖ ^ 2 - 2
    rw [hsub, Pi.sub_apply, hf, MeasureTheory.condExp_const hY_meas.comap_le _,
      show ∫ w : Fin 1 → Euc 2, f (Y x, w)
        ∂(Measure.pi fun _ : Fin 1 ↦ normalMeansLaw 0 1) = ‖Y x‖ ^ 2 + 4 from hint_eval (Y x)]
    ring
  have hirr : irreducibleVariance P Y (cbExactMeanEstimator 1 (1 / 2) Y ω 0) = 4 := by
    rw [irreducibleVariance_apply, variance_congr hce_cb]
    have hsm : AEStronglyMeasurable (fun y : Euc 2 ↦ ‖y‖ ^ 2) (normalMeansLaw 0 1) :=
      (continuous_norm.pow 2).measurable.aestronglyMeasurable
    have hmap : Var[fun x ↦ ‖Y x‖ ^ 2 - 2; P] =
        Var[fun y : Euc 2 ↦ ‖y‖ ^ 2 - 2; normalMeansLaw 0 1] := by
      have hm := variance_map (μ := P) (X := fun y : Euc 2 ↦ ‖y‖ ^ 2 - 2) (Y := Y)
        (hY.map_eq ▸ (hsm.sub aestronglyMeasurable_const).aemeasurable) hY.aemeasurable
      rw [hY.map_eq] at hm
      exact hm.symm
    rw [hmap, variance_sub_const hsm (2 : ℝ), variance_norm_sq_normalMeansLaw_zero (n := 2) 1]
    norm_num
  have hred : reducibleVariance P Y (cbExactMeanEstimator 1 (1 / 2) Y ω 0) = 32 := by
    rw [reducibleVariance_cbExactMeanEstimator_zero one_pos hα hY_meas hω_meas hY hω hYω hω_indep]
    have hm : ∫ y : Euc 2, y ∂normalMeansLaw 0 1 = 0 := by
      rw [normalMeansLaw_def, integral_id_multivariateGaussian]
    have hv := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (normalMeansLaw (n := 2) 0 1) IsGaussian.memLp_two_id 0
    simp only [sub_zero, hm, norm_zero, zero_pow (OfNat.ofNat_ne_zero 2), zero_add] at hv
    rw [normalMeansLaw_def, TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (sq_nonneg 1))] at hv
    simp only [one_pow, one_smul, Matrix.trace_one, Fintype.card_fin] at hv
    rw [normalMeansLaw_def]; simp only [one_pow, one_smul]; rw [hv]; norm_num
  refine ⟨hirr, hred, ?_⟩
  rw [hirr]; norm_num

end Papers.arxiv_2111_09447
