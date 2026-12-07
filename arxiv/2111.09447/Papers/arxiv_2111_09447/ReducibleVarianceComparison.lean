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
import TauCeti.Probability.Independence.CondExp

/-!
# Reducible Variance of Breiman–Ye Estimators and Paired Model Comparisons

Constant-estimator counterexample to Remark 9 (`\eqref{eq:by_rvar_bd}`) for the empirically
centered `byEstimator`, repaired reducible-variance asymptotics for Breiman's
`uncenteredByEstimator`, and reducible-variance asymptotics for paired model-selection differences
`cbEstimator σ α Y ω g - cbEstimator σ α Y ω gtilde` (Remark 10), formalized under standard Lean
axioms.

## Main declarations

- `reducibleVariance_byEstimator_const_eq_zero`,
  `exists_reducibleVariance_byEstimator_eq_zero_not_isBigO`
- `uncenteredByEstimator`, `uncenteredByEstimator_eq_breimanSampleCov`,
  `isLittleO_reducibleVariance_uncenteredByEstimator`,
  `isBigO_reducibleVariance_uncenteredByEstimator_of_shift_fourthMoment`
- `isLittleO_reducibleVariance_cbEstimator_sub`,
  `isBigO_reducibleVariance_cbEstimator_sub_of_shift_fourthMoment`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 4.2
  Remarks 9 & 10 (`\eqref{eq:by_rvar_bd}`, `\eqref{eq:cb_rvar_diff_bd}`).

## Formalization Notes

- Remark 9 (`\eqref{eq:by_rvar_bd}`, line 1060) fails for the empirically centered `byEstimator` on
  nonzero constant estimators (`exists_reducibleVariance_byEstimator_eq_zero_not_isBigO`) and holds
  for Breiman's uncentered estimator `uncenteredByEstimator`.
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


/-- Any constant estimator `g = fun _ ↦ c` has zero empirical bootstrap sample covariance
`bootstrapSampleCov`, hence zero reducible variance for `byEstimator`. -/
theorem reducibleVariance_byEstimator_const_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} (σ α : ℝ)
    {Y : Ω → Euc n} (hY_meas : Measurable Y) (hY : MemLp Y 2 P)
    (ω : Fin B → Ω → Euc n) (c : Euc n) :
    reducibleVariance P Y (byEstimator σ α Y ω (fun _ ↦ c)) = 0 := by
  have hcov_zero (i : Fin n) (x : Ω) :
      bootstrapSampleCov α Y ω (fun _ ↦ c) i x = 0 := by
    rw [bootstrapSampleCov_apply]
    have hsum : ∑ b : Fin B, (bootstrapDraw α Y ω b x i - bootstrapMeanCoord α Y ω i x) * c i =
        (∑ b : Fin B, bootstrapDraw α Y ω b x i -
          (B : ℝ) * bootstrapMeanCoord α Y ω i x) * c i := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum]
    by_cases hB0 : (B : ℝ) = 0
    · have hB_eq : B = 0 := Nat.cast_eq_zero.mp hB0
      subst hB_eq; simp
    · rw [bootstrapMeanCoord_apply, mul_inv_cancel_left₀ hB0, sub_self, zero_mul, mul_zero]
  have hby_eq : byEstimator σ α Y ω (fun _ ↦ c) = fun x ↦ ‖Y x - c‖ ^ 2 - (n : ℝ) * σ ^ 2 := by
    ext x; rw [byEstimator_apply]; simp_rw [hcov_zero]; simp
  have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun x ↦ ‖Y x - c‖ ^ 2 - (n : ℝ) * σ ^ 2) :=
    (((continuous_norm.pow 2).measurable.comp (measurable_id.sub measurable_const)).comp
      (comap_measurable Y)).sub measurable_const |>.stronglyMeasurable
  have hint : Integrable (fun x ↦ ‖Y x - c‖ ^ 2 - (n : ℝ) * σ ^ 2) P :=
    (hY.sub (memLp_const c)).norm.integrable_sq.sub (integrable_const _)
  rw [reducibleVariance_apply, hby_eq]
  simp_rw [ProbabilityTheory.condVarGiven_def,
    ProbabilityTheory.condVar_of_stronglyMeasurable_eq_zero (hm := hY_meas.comap_le) hsm hint]
  simp

/-- Counterexample showing that Remark 9 (`eq:by_rvar_bd`) fails for the empirically centered
`byEstimator` on a nonzero constant estimator `g = fun _ ↦ EuclideanSpace.single 0 1` (`B = 2`,
`n = 1`, `θ = 0`, `σ = 1`). -/
theorem exists_reducibleVariance_byEstimator_eq_zero_not_isBigO :
    let g : Euc 1 → Euc 1 := fun _ ↦ EuclideanSpace.single 0 1
    let P := canonicalMeasure (0 : Euc 1) 1 2
    Continuous g ∧ (∀ β : ℝ, MemLp g 4 (elevatedNormalLaw 0 1 β)) ∧
      (∀ α : ℝ, reducibleVariance P canonicalY (byEstimator 1 α canonicalY canonicalNoise g) = 0) ∧
      ¬ ((fun α ↦ reducibleVariance P canonicalY (byEstimator 1 α canonicalY canonicalNoise g) -
          (4 * (1 : ℝ) ^ 2 / ((2 : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw 0 1)
        =O[𝓝[>] 0] (fun α ↦ 1 / ((2 : ℝ) * Real.sqrt α))) := by
  intro g P
  have hg_cont : Continuous g := continuous_const
  have hg4 (β : ℝ) : MemLp g 4 (elevatedNormalLaw 0 1 β) := memLp_const _
  have hrvar (α : ℝ) :
      reducibleVariance P canonicalY (byEstimator 1 α canonicalY canonicalNoise g) = 0 :=
    reducibleVariance_byEstimator_const_eq_zero 1 α measurable_fst
      ((hasLaw_canonicalY 0 1 2).memLp IsGaussian.memLp_two_id) _ _
  have hnorm_g : ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw 0 1 = 1 := by
    simp [g, integral_const, probReal_univ]
  refine ⟨hg_cont, hg4, hrvar, fun hBigO ↦ ?_⟩
  have hrew : (fun α ↦ reducibleVariance P canonicalY
      (byEstimator 1 α canonicalY canonicalNoise g) -
      (4 * (1 : ℝ) ^ 2 / ((2 : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw 0 1) =
      fun α ↦ -(4 / ((2 : ℝ) * α)) := by
    ext α; rw [hrvar α, hnorm_g]; ring
  rw [hrew] at hBigO
  obtain ⟨C, hC_ev⟩ := hBigO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hC_ev
  let M := max C 1
  let α₀ := min (δ / 2) (1 / (M + 1) ^ 2)
  have hα₀_pos : 0 < α₀ := lt_min (half_pos hδ_pos) (by positivity)
  have hα₀_ltδ : α₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have h1 := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hα₀_pos]; exact hα₀_ltδ) hα₀_pos
  rw [Real.norm_eq_abs, abs_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((2 : ℝ) * Real.sqrt α₀)),
    abs_of_pos (by positivity : 0 < 4 / ((2 : ℝ) * α₀))] at h1
  have hsq : Real.sqrt α₀ ≤ 1 / (M + 1) := by
    refine (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq ?_
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
  have hmul : 2 / α₀ ≤ M / (2 * Real.sqrt α₀) := by
    have hM_le := mul_le_mul_of_nonneg_right (le_max_left C 1)
      (by positivity : 0 ≤ 1 / ((2 : ℝ) * Real.sqrt α₀))
    nlinarith [show 4 / ((2 : ℝ) * α₀) = 2 / α₀ by ring,
      show M * (1 / ((2 : ℝ) * Real.sqrt α₀)) = M / (2 * Real.sqrt α₀) by ring]
  have h2 : 4 * Real.sqrt α₀ ≤ M * α₀ := by
    have h3 := (div_le_div_iff₀ hα₀_pos (by positivity : 0 < 2 * Real.sqrt α₀)).mp hmul
    nlinarith
  have h4 : 4 ≤ M * Real.sqrt α₀ := by
    have : M * α₀ = (M * Real.sqrt α₀) * Real.sqrt α₀ := by
      rw [mul_assoc, Real.mul_self_sqrt hα₀_pos.le]
    nlinarith [Real.sqrt_pos.mpr hα₀_pos]
  have h5 : M * Real.sqrt α₀ ≤ M / (M + 1) :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  have h6 : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Uncentered Breiman–Ye parametric bootstrap risk estimator using the known bootstrap-draw
center `Y` rather than the empirical mean `bootstrapMeanCoord`:
`‖Y - g(Y)‖^2 + (2 / (B * √α)) * ∑_b ⟪ω^b, g(Y^{*b})⟫ - n * σ^2`. -/
def uncenteredByEstimator {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) : ℝ :=
  ‖Y x - g (Y x)‖ ^ 2 +
    (2 / ((B : ℝ) * Real.sqrt α)) * (∑ b : Fin B, ⟪ω b x, g (bootstrapDraw α Y ω b x)⟫) -
    (n : ℝ) * σ ^ 2

theorem uncenteredByEstimator_def {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) :
    uncenteredByEstimator σ α Y ω g = fun x ↦ ‖Y x - g (Y x)‖ ^ 2 +
      (2 / ((B : ℝ) * Real.sqrt α)) * (∑ b : Fin B, ⟪ω b x, g (bootstrapDraw α Y ω b x)⟫) -
      (n : ℝ) * σ ^ 2 := by rfl

@[simp, grind =]
theorem uncenteredByEstimator_apply {Ω : Type*} {n B : ℕ} (σ α : ℝ) (Y : Ω → Euc n)
    (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    uncenteredByEstimator σ α Y ω g x = ‖Y x - g (Y x)‖ ^ 2 +
      (2 / ((B : ℝ) * Real.sqrt α)) * (∑ b : Fin B, ⟪ω b x, g (bootstrapDraw α Y ω b x)⟫) -
      (n : ℝ) * σ ^ 2 := by rfl

/-- Exact algebraic relation expressing `uncenteredByEstimator` via Breiman's noise covariance
estimator `breimanSampleCov` scaled by `((B : ℝ) - 1) / (B : ℝ)` when `1 < B` and `0 < α`. -/
theorem uncenteredByEstimator_eq_breimanSampleCov {Ω : Type*} {n B : ℕ} (hB : 1 < B) {α : ℝ}
    (hα : 0 < α) (σ : ℝ) (Y : Ω → Euc n) (ω : Fin B → Ω → Euc n) (g : Euc n → Euc n) (x : Ω) :
    uncenteredByEstimator σ α Y ω g x =
      ‖Y x - g (Y x)‖ ^ 2 +
        (((B : ℝ) - 1) / (B : ℝ)) * (2 / α) * ∑ i : Fin n, breimanSampleCov α Y ω g i x -
        (n : ℝ) * σ ^ 2 := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB1 : (B : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hB.ne')
  have hsq : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hcoord (b : Fin B) : ⟪ω b x, g (bootstrapDraw α Y ω b x)⟫ =
      (Real.sqrt α)⁻¹ * ∑ i : Fin n,
        (bootstrapDraw α Y ω b x i - Y x i) * g (bootstrapDraw α Y ω b x) i := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bootstrapDraw_apply, RCLike.inner_apply, conj_trivial]; field_simp [hsq]
  rw [uncenteredByEstimator_apply]; congr 1; congr 1
  simp_rw [hcoord, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [breimanSampleCov_apply, ← Finset.mul_sum]
  field_simp [hB0, hsq, hB1]; rw [Real.sq_sqrt hα.le]; ring

private lemma uncenteredBy_asymptotic_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mu := ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ
    ((fun α ↦ reducibleVariance P Y (uncenteredByEstimator σ α Y ω g) -
        (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    (((fun α ↦ ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      (fun α ↦ reducibleVariance P Y (uncenteredByEstimator σ α Y ω g) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu)
        =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α))) := by
  intro Q Mu
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  have hg4_0 : MemLp g 4 μY := by
    dsimp only [μY]; rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hg4
  have hfst := (MeasureTheory.measurePreserving_fst (μ := μY) (ν := μ0)).hasLaw
  have hc₀_int : Integrable (fun y : Euc n ↦ ‖y - g y‖ ^ 2 - (n : ℝ) * σ ^ 2) μY :=
    ((IsGaussian.memLp_id _ (4 : ℕ) (by simp)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4) |>.sub
      (hg4_0.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).norm.integrable_sq.sub
      (integrable_const _)
  have hc₀_meas : Measurable (fun y : Euc n ↦ ‖y - g y‖ ^ 2 - (n : ℝ) * σ ^ 2) :=
    ((measurable_id.sub hg_meas).norm.pow_const 2).sub_const _
  have hbound : ∀ α ∈ Set.Ioo 0 β,
      |reducibleVariance P Y (uncenteredByEstimator σ α Y ω g) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤
        (B : ℝ)⁻¹ * (0 + (4 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
          Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) *
            Real.sqrt (Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) +
          2 * Real.sqrt 0 * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
            (8 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) := by
    intro α hα
    have hgα := memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1])
      hα.2.le hg4
    have hgQ := (hasLaw_prod_bootstrap_local θ σ hα.1.le).memLp_fun_comp hgα
    have hsh_meas : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
      hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
    let h : Euc n × Euc n → ℝ := fun p ↦ (2 / Real.sqrt α) * ⟪p.2, g (p.1 + Real.sqrt α • p.2)⟫
    have hh_m : Measurable h := (measurable_inner_euc measurable_snd hsh_meas).const_mul _
    have hh2 : MemLp h 2 Q := (memLp_inner_snd_of_memLp_four hgQ).const_mul _
    have hrep_fn : uncenteredByEstimator σ α Y ω g = fun x ↦
        (‖Y x - g (Y x)‖ ^ 2 - (n : ℝ) * σ ^ 2) + (B : ℝ)⁻¹ * ∑ b : Fin B, h (Y x, ω b x) := by
      ext x; rw [uncenteredByEstimator_apply]; dsimp only [h]
      simp_rw [bootstrapDraw_apply, ← Finset.mul_sum]; ring
    have hred := reducibleVariance_avg_eq_inv_mul hB hY_meas hω_meas hY hω hYω hω_indep
      hc₀_meas hc₀_int hh_m hh2
    rw [← hrep_fn] at hred
    have heq : (fun y ↦ Var[fun z : Euc n ↦ h (y, z); μ0]) =
        fun y ↦ Var[fun z : Euc n ↦ (0 : ℝ) -
          (2 / Real.sqrt α) * ⟪z, (-g y) + (g y - g (y + Real.sqrt α • z))⟫; μ0] := by
      ext y; congr 1; ext z; dsimp only [h]
      rw [show -g y + (g y - g (y + Real.sqrt α • z)) = -g (y + Real.sqrt α • z) by abel,
        inner_neg_right]; ring
    rw [heq] at hred
    have h0_bd : ∫ _ : Euc n × Euc n, ((0 : ℝ)) ^ 2 ∂Q ≤ (0 : ℝ) := by simp
    have hr := rvar_singleDraw_bound hB hα.1 (b := fun _ ↦ (0 : ℝ)) measurable_const
      (memLp_const 0) h0_bd hg_meas.neg hg4_0.neg ((hg_meas.comp measurable_fst).sub hsh_meas)
      ((hfst.memLp_fun_comp hg4_0).sub hgQ) hred
    dsimp only [Mu, μY, μ0, Q]
    simpa only [Pi.neg_apply, norm_neg, Pi.sub_apply, Function.comp_apply] using hr
  have hmain := singleDraw_rvar_asymptotics hB hβ le_rfl
    (fun α _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) hbound
  exact ⟨hmain.1 (tendsto_integral_norm_sub_pow_four_zero hβ hg4),
    fun hs ↦ (hmain.2 hs).choose_spec.2.choose_spec.2.2⟩

/-- Unconditional reducible-variance asymptotic for `uncenteredByEstimator`:
`RVar(BY_uncentered_α(g)) = (4 σ^2 / (B α)) E‖g(Y)‖^2 + o(1 / (B α))` as `α → 0⁺`. -/
theorem isLittleO_reducibleVariance_uncenteredByEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ}
    (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    (fun α ↦ reducibleVariance P Y (uncenteredByEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α)) :=
  (uncenteredBy_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4).1

/-- `O(1 / (B √α))` reducible-variance bound for `uncenteredByEstimator` under `O(α^2)`
fourth-moment shift regularity. -/
theorem isBigO_reducibleVariance_uncenteredByEstimator_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g : Euc n → Euc n} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    (fun α ↦ reducibleVariance P Y (uncenteredByEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)) :=
  (uncenteredBy_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4).2 hshift

private def cbSubB {n : ℕ} (g gtilde : Euc n → Euc n) (α : ℝ) (p : Euc n × Euc n) : ℝ :=
  ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 - ‖p.1 - gtilde (p.1 + Real.sqrt α • p.2)‖ ^ 2

private def cbSubDelta {n : ℕ} (g gtilde : Euc n → Euc n) (α : ℝ) (p : Euc n × Euc n) : Euc n :=
  (g p.1 - gtilde p.1) - (g (p.1 + Real.sqrt α • p.2) - gtilde (p.1 + Real.sqrt α • p.2))

private lemma cbEstimator_sub_asymptotic_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g gtilde : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hgt_meas : Measurable gtilde) (hgt4 : MemLp gtilde 4 (elevatedNormalLaw θ σ β)) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mu := ∫ y, ‖g y - gtilde y‖ ^ 2 ∂normalMeansLaw θ σ
    ((fun α ↦ reducibleVariance P Y
        (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) -
        (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    (((fun α ↦ ∫ p, ‖(g p.1 - gtilde p.1) -
        (g (p.1 + Real.sqrt α • p.2) - gtilde (p.1 + Real.sqrt α • p.2))‖ ^ 4 ∂Q)
        =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      (fun α ↦ reducibleVariance P Y
          (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu)
        =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α))) := by
  intro Q Mu
  let μY := normalMeansLaw θ σ; let μ0 := normalMeansLaw (n := n) 0 σ
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_uniform_fourthMoment_bound hβ hg4
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_uniform_fourthMoment_bound hβ hgt4
  have hg4_0 : MemLp g 4 μY := by
    dsimp only [μY]; rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hg4
  have hgt4_0 : MemLp gtilde 4 μY := by
    dsimp only [μY]; rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hgt4
  have hfst := (MeasureTheory.measurePreserving_fst (μ := μY) (ν := μ0)).hasLaw
  have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q :=
    hfst.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
  let D4 : ℝ → ℝ := fun α ↦ ∫ p, ‖(g p.1 - gtilde p.1) -
    (g (p.1 + Real.sqrt α • p.2) - gtilde (p.1 + Real.sqrt α • p.2))‖ ^ 4 ∂Q
  have hbound : ∀ α ∈ Set.Ioo 0 (β / 2),
      |reducibleVariance P Y
          (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) -
          (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤
        (B : ℝ)⁻¹ * (2 * (M₁ + M₂) + (4 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) *
          Real.sqrt (D4 α) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) *
            Real.sqrt (Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) * Real.sqrt (D4 α)) +
          2 * Real.sqrt (2 * (M₁ + M₂)) * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
            (8 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂μ0) * Real.sqrt (D4 α))) := by
    intro α hα
    have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
      memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1])
        (by linarith [hα.2]) hg4
    have hgtα : MemLp gtilde 4 (elevatedNormalLaw θ σ α) :=
      memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1])
        (by linarith [hα.2]) hgt4
    have hgQ := (hasLaw_prod_bootstrap_local θ σ hα.1.le).memLp_fun_comp hgα
    have hgtQ := (hasLaw_prod_bootstrap_local θ σ hα.1.le).memLp_fun_comp hgtα
    let b₁ : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
    let b₂ : Euc n × Euc n → ℝ := fun p ↦ ‖p.1 - gtilde (p.1 + Real.sqrt α • p.2)‖ ^ 2
    have hsh1_m : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
      hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
    have hsh2_m : Measurable (fun p : Euc n × Euc n ↦ gtilde (p.1 + Real.sqrt α • p.2)) :=
      hgt_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
    have hb1_m : Measurable b₁ := (measurable_fst.sub hsh1_m).norm.pow_const 2
    have hb2_m : Measurable b₂ := (measurable_fst.sub hsh2_m).norm.pow_const 2
    have hb1_2 : MemLp b₁ 2 Q := memLp_two_norm_sq_of_memLp_four (hp1.sub hgQ)
    have hb2_2 : MemLp b₂ 2 Q := memLp_two_norm_sq_of_memLp_four (hp1.sub hgtQ)
    have hB_m : Measurable (cbSubB g gtilde α) := hb1_m.sub hb2_m
    have hB_2 : MemLp (cbSubB g gtilde α) 2 Q := hb1_2.sub hb2_2
    have hδ_m : Measurable (cbSubDelta g gtilde α) :=
      ((hg_meas.sub hgt_meas).comp measurable_fst).sub (hsh1_m.sub hsh2_m)
    have hδ_4 : MemLp (cbSubDelta g gtilde α) 4 Q :=
      (hfst.memLp_fun_comp (hg4_0.sub hgt4_0)).sub (hgQ.sub hgtQ)
    let hh : Euc n × Euc n → ℝ := fun p ↦ cbSubB g gtilde α p -
      (2 / Real.sqrt α) * ⟪p.2, (gtilde p.1 - g p.1) + cbSubDelta g gtilde α p⟫
    have hh_m : Measurable hh := hB_m.sub ((measurable_inner_euc measurable_snd
      (((hgt_meas.sub hg_meas).comp measurable_fst).add hδ_m)).const_mul _)
    have hh_2 : MemLp hh 2 Q := hB_2.sub ((memLp_inner_snd_of_memLp_four
      ((hfst.memLp_fun_comp (hgt4_0.sub hg4_0)).add hδ_4)).const_mul _)
    have hdiff_fn : (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) =
        fun x ↦ (0 : ℝ) + (B : ℝ)⁻¹ * ∑ b_i : Fin B, hh (Y x, ω b_i x) := by
      ext x; simp only [cbEstimator_apply]
      have hpt (b_i : Fin B) :
          (‖coupledDraw α Y ω b_i x - g (bootstrapDraw α Y ω b_i x)‖ ^ 2 - ‖ω b_i x‖ ^ 2 / α) -
            (‖coupledDraw α Y ω b_i x - gtilde (bootstrapDraw α Y ω b_i x)‖ ^ 2 -
              ‖ω b_i x‖ ^ 2 / α) = hh (Y x, ω b_i x) := by
        have h1 := cb_singleDraw_eq hα.1 g (Y x) (ω b_i x)
        have h2 := cb_singleDraw_eq hα.1 gtilde (Y x) (ω b_i x)
        simp only [coupledDraw_apply, bootstrapDraw_apply] at h1 h2 ⊢
        dsimp only [hh, cbSubB, cbSubDelta]
        have hin : ⟪ω b_i x, (gtilde (Y x) - g (Y x)) +
            ((g (Y x) - gtilde (Y x)) -
              (g (Y x + Real.sqrt α • ω b_i x) - gtilde (Y x + Real.sqrt α • ω b_i x)))⟫ =
            ⟪ω b_i x, Y x - g (Y x + Real.sqrt α • ω b_i x)⟫ -
              ⟪ω b_i x, Y x - gtilde (Y x + Real.sqrt α • ω b_i x)⟫ := by
          rw [show (gtilde (Y x) - g (Y x)) + ((g (Y x) - gtilde (Y x)) -
              (g (Y x + Real.sqrt α • ω b_i x) - gtilde (Y x + Real.sqrt α • ω b_i x))) =
              (Y x - g (Y x + Real.sqrt α • ω b_i x)) -
                (Y x - gtilde (Y x + Real.sqrt α • ω b_i x)) by abel, inner_sub_right]
        rw [hin]; linarith
      have hsum : ((B : ℝ)⁻¹ * ∑ b_i : Fin B,
            (‖coupledDraw α Y ω b_i x - g (bootstrapDraw α Y ω b_i x)‖ ^ 2 - ‖ω b_i x‖ ^ 2 / α) -
            (n : ℝ) * σ ^ 2) -
          ((B : ℝ)⁻¹ * ∑ b_i : Fin B,
            (‖coupledDraw α Y ω b_i x - gtilde (bootstrapDraw α Y ω b_i x)‖ ^ 2 -
              ‖ω b_i x‖ ^ 2 / α) -
            (n : ℝ) * σ ^ 2) =
          (B : ℝ)⁻¹ * ∑ b_i : Fin B,
            ((‖coupledDraw α Y ω b_i x - g (bootstrapDraw α Y ω b_i x)‖ ^ 2 - ‖ω b_i x‖ ^ 2 / α) -
            (‖coupledDraw α Y ω b_i x - gtilde (bootstrapDraw α Y ω b_i x)‖ ^ 2 -
              ‖ω b_i x‖ ^ 2 / α)) := by
        rw [show ∀ (a c d e : ℝ),
          (a * c - e) - (a * d - e) = a * (c - d) from fun _ _ _ _ ↦ by ring,
          ← Finset.sum_sub_distrib]
      rw [zero_add, hsum]; simp_rw [hpt]
    have hred := reducibleVariance_avg_eq_inv_mul (c₀ := fun _ : Euc n ↦ (0 : ℝ))
      hB hY_meas hω_meas hY hω hYω hω_indep measurable_const (integrable_const _) hh_m hh_2
    rw [← hdiff_fn] at hred
    have hb_bd : ∫ p, (cbSubB g gtilde α p) ^ 2 ∂Q ≤ 2 * (M₁ + M₂) := by
      have hsq_le : ∫ p, (cbSubB g gtilde α p) ^ 2 ∂Q ≤
          2 * ((∫ p, (b₁ p) ^ 2 ∂Q) + ∫ p, (b₂ p) ^ 2 ∂Q) := by
        rw [← integral_add hb1_2.integrable_sq hb2_2.integrable_sq, ← integral_const_mul]
        refine integral_mono_ae hB_2.integrable_sq
          ((hb1_2.integrable_sq.add hb2_2.integrable_sq).const_mul 2) (.of_forall fun p ↦ ?_)
        dsimp only [cbSubB]; nlinarith [sq_nonneg (b₁ p + b₂ p)]
      have h1 := hM₁ α ⟨hα.1.le, hα.2.le⟩
      have h2 := hM₂ α ⟨hα.1.le, hα.2.le⟩
      simp only [b₁, b₂, ← pow_mul] at hsq_le ⊢; linarith
    have hr := rvar_singleDraw_bound hB hα.1 hB_m hB_2 hb_bd (hgt_meas.sub hg_meas)
      (hgt4_0.sub hg4_0) hδ_m hδ_4 hred
    have hMu_eq : ∫ y, ‖(gtilde - g) y‖ ^ 2 ∂μY = Mu := by
      dsimp only [Mu, μY]
      exact integral_congr_ae (.of_forall fun y ↦ by
        dsimp only [Pi.sub_apply]; rw [norm_sub_rev (gtilde y) (g y)])
    have hr' := hr; rw [hMu_eq] at hr'
    dsimp only [cbSubDelta, D4, μ0, Q] at hr' ⊢
    exact hr'
  have hmain := singleDraw_rvar_asymptotics hB (half_pos hβ) (by linarith)
    (fun α _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) hbound
  have ht : Tendsto D4 (𝓝[>] 0) (𝓝 0) := by
    simpa [D4] using tendsto_integral_norm_sub_pow_four_zero hβ (hg4.sub hgt4)
  exact ⟨hmain.1 ht, fun hs ↦ (hmain.2 hs).choose_spec.2.choose_spec.2.2⟩

/-- Unconditional reducible-variance asymptotic for paired coupled-bootstrap model comparison
`cbEstimator σ α Y ω g - cbEstimator σ α Y ω gtilde` (Remark 10):
`RVar(CB_α(g) - CB_α(gtilde)) = (4 σ^2 / (B α)) E‖g(Y) - gtilde(Y)‖^2 + o(1 / (B α))`. -/
theorem isLittleO_reducibleVariance_cbEstimator_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ}
    (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g gtilde : Euc n → Euc n} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hgt_meas : Measurable gtilde) (hgt4 : MemLp gtilde 4 (elevatedNormalLaw θ σ β)) :
    (fun α ↦ reducibleVariance P Y
        (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y - gtilde y‖ ^ 2 ∂normalMeansLaw θ σ)
      =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α)) :=
  (cbEstimator_sub_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hg4 hgt_meas hgt4).1

/-- `O(1 / (B √α))` reducible-variance bound for paired coupled-bootstrap differences
`cbEstimator σ α Y ω g - cbEstimator σ α Y ω gtilde` under `O(α^2)` fourth-moment shift regularity
of `g - gtilde`. -/
theorem isBigO_reducibleVariance_cbEstimator_sub_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β) {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n}
    {g gtilde : Euc n → Euc n} (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hgt_meas : Measurable gtilde) (hgt4 : MemLp gtilde 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n,
        ‖(g p.1 - gtilde p.1) -
          (g (p.1 + Real.sqrt α • p.2) - gtilde (p.1 + Real.sqrt α • p.2))‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    (fun α ↦ reducibleVariance P Y
        (fun x ↦ cbEstimator σ α Y ω g x - cbEstimator σ α Y ω gtilde x) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖g y - gtilde y‖ ^ 2 ∂normalMeansLaw θ σ)
      =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)) :=
  (cbEstimator_sub_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hg4 hgt_meas hgt4).2 hshift

end Papers.arxiv_2111_09447
