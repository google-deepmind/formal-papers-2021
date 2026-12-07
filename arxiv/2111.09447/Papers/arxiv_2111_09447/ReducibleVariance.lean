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
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2111_09447.Bias
import Papers.arxiv_2111_09447.SingleDrawAsymptotics

/-!
# Reducible Variance of the Coupled Bootstrap Estimator

Main reducible-variance asymptotics for `cbEstimator` (Section 4.2 Proposition 4): unconditional
`o(1 / (B α))` decay under `MemLp g 4 (elevatedNormalLaw θ σ β)`, sharp `O(1 / (B √α))`
remainder under `O(α²)` fourth-moment shift regularity or Lipschitz continuity, and the step-
function counterexample refuting the Appendix E.2 claim `E‖g(Y) - g(Y^*)‖² = O(α)`, formalized
under standard Lean axioms.

## Main declarations

- `isLittleO_reducibleVariance_cbEstimator`,
  `exists_bound_reducibleVariance_cbEstimator_of_shift_fourthMoment`,
  `isBigO_reducibleVariance_cbEstimator_of_shift_fourthMoment`,
  `isBigO_reducibleVariance_cbEstimator_of_lipschitz`, `not_isBigO_shift_sq_step`,
  `appE2_var_c_extra_n_ne`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 4.2
  (`\label{prop:cb_rvar}`, `\eqref{eq:cb_rvar_bd}`) & Appendix E.2.

## Formalization Notes

- Appendix E.2 (`paper_revised_toarxiv.tex`, line 2283) asserts `E‖g(Y) - g(Y^*)‖² = O(α)` under
  `E‖g(Y_β)‖⁴ < ∞` alone, which fails for bounded step functions (`not_isBigO_shift_sq_step`); see
  `WeierstrassCounterexample.lean` for the bounded continuous counterexample to `O(1 / (B √α))`.
  Line 2286 also writes `\Var_ω(c) = (4 n σ² / α) ‖Y - g(Y)‖₂²` with an extraneous factor `n`
  (`appE2_var_c_extra_n_ne`), though Proposition 4 (`\eqref{eq:cb_rvar_bd}`) states the true
  `4 σ²` constant without `n`.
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


private lemma cbEstimator_asymptotic_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mu := ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ
    ((fun α ↦ reducibleVariance P Y (cbEstimator σ α Y ω g) - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu)
        =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α))) ∧
    (((fun α ↦ ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) →
      ∃ C > 0, ∃ δ₁ > 0,
        (∀ α ∈ Set.Ioo 0 δ₁,
          |reducibleVariance P Y (cbEstimator σ α Y ω g) - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤
            C / ((B : ℝ) * Real.sqrt α)) ∧
        ((fun α ↦ reducibleVariance P Y (cbEstimator σ α Y ω g) -
            (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu) =O[𝓝[>] 0]
          (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)))) := by
  intro Q Mu
  obtain ⟨Mb, hMb_nn, hMb⟩ := exists_uniform_fourthMoment_bound hβ hg4
  have hg4_0 : MemLp g 4 (normalMeansLaw θ σ) := by
    rw [← elevatedNormalLaw_zero θ σ]
    exact memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by norm_num) hβ.le hg4
  have hu₀ : MemLp (fun y : Euc n ↦ y - g y) 4 (normalMeansLaw θ σ) :=
    (IsGaussian.memLp_id _ (4 : ℕ) (by simp)).sub hg4_0
  have hbound : ∀ α ∈ Set.Ioo 0 (β / 2),
      |reducibleVariance P Y (cbEstimator σ α Y ω g) - (4 * σ ^ 2 / ((B : ℝ) * α)) * Mu| ≤
        (B : ℝ)⁻¹ * (Mb + (4 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ) *
          Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q) +
          (8 / α) * Real.sqrt (σ ^ 2 * Mu) *
            Real.sqrt (Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q)) +
          2 * Real.sqrt Mb * Real.sqrt ((8 * σ ^ 2 / α) * Mu +
            (8 / α) * Real.sqrt (∫ z : Euc n, ‖z‖ ^ 4 ∂normalMeansLaw 0 σ) *
              Real.sqrt (∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4 ∂Q))) := by
    intro α hα
    have hgα : MemLp g 4 (elevatedNormalLaw θ σ α) :=
      memLp_elevatedNormalLaw_of_le (by norm_num) (by simp) (by linarith [hα.1])
        (by linarith [hα.2]) hg4
    have hrep := reducibleVariance_cbEstimator_eq_inv_mul hB hα.1 hY_meas hω_meas hY hω hYω
      hω_indep hg_meas hgα
    have hfst := (MeasureTheory.measurePreserving_fst (μ := normalMeansLaw θ σ)
      (ν := normalMeansLaw (n := n) 0 σ)).hasLaw
    have hp1 : MemLp (Prod.fst : Euc n × Euc n → Euc n) 4 Q :=
      hfst.memLp (IsGaussian.memLp_id _ (4 : ℕ) (by simp))
    have hgQ := (hasLaw_prod_bootstrap_local θ σ hα.1.le).memLp_fun_comp hgα
    have hsh_m : Measurable (fun p : Euc n × Euc n ↦ g (p.1 + Real.sqrt α • p.2)) :=
      hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd))
    have hb_bd : ∫ p : Euc n × Euc n,
        (‖p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2) ^ 2 ∂Q ≤ Mb := by
      have h4 := hMb α ⟨hα.1.le, hα.2.le⟩
      refine (integral_congr_ae (.of_forall fun p ↦ by simp only [← pow_mul])).symm.trans_le h4
    refine rvar_singleDraw_bound hB hα.1
      ((measurable_fst.sub hsh_m).norm.pow_const 2)
      (memLp_two_norm_sq_of_memLp_four (hp1.sub hgQ)) hb_bd
      (measurable_id.sub hg_meas) hu₀ ((hg_meas.comp measurable_fst).sub hsh_m)
      ((hfst.memLp_fun_comp hg4_0).sub hgQ) ?_
    rw [hrep]; congr 2; ext y; congr 1; ext z; simp [sub_add_sub_cancel]
  have hmain := singleDraw_rvar_asymptotics hB (half_pos hβ) hMb_nn
    (fun α _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) hbound
  exact ⟨hmain.1 (tendsto_integral_norm_sub_pow_four_zero hβ hg4), hmain.2⟩

/-- Unconditional reducible-variance asymptotic: under `MemLp g 4 (elevatedNormalLaw θ σ β)` alone
(`0 < β`, `0 < B`), `reducibleVariance` of `cbEstimator` satisfies
`RVar(CB_α(g)) = (4 σ^2 / (B α)) E‖Y - g(Y)‖^2 + o(1 / (B α))` as `α → 0⁺`. -/
theorem isLittleO_reducibleVariance_cbEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n B : ℕ} {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β)) :
    (fun α ↦ reducibleVariance P Y (cbEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =o[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * α)) :=
  (cbEstimator_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep hg_meas hg4).1

/-- Explicit `O(1 / (B √α))` reducible-variance bound under fourth-moment shift regularity: if
`∫ ‖g(Y) - g(Y + √α ω)‖^4 = O(α^2)` as `α → 0⁺`, there exist `C > 0` and `δ > 0` such that
`|RVar(CB_α(g)) - (4 σ^2 / (B α)) E‖Y - g(Y)‖^2| ≤ C / (B √α)` for all `α ∈ (0, δ)`. -/
theorem exists_bound_reducibleVariance_cbEstimator_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    ∃ C > 0, ∃ δ > 0, ∀ α ∈ Set.Ioo 0 δ,
      |reducibleVariance P Y (cbEstimator σ α Y ω g) -
        (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ| ≤
        C / ((B : ℝ) * Real.sqrt α) := by
  obtain ⟨C, hC, δ, hδ, hbd, _⟩ :=
    (cbEstimator_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep
      hg_meas hg4).2 hshift
  exact ⟨C, hC, δ, hδ, hbd⟩

/-- Asymptotic `O(1 / (B √α))` reducible-variance remainder for `cbEstimator` under `O(α^2)`
fourth-moment shift regularity. -/
theorem isBigO_reducibleVariance_cbEstimator_of_shift_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ β : ℝ} (hB : 0 < B) (hβ : 0 < β)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_meas : Measurable g) (hg4 : MemLp g 4 (elevatedNormalLaw θ σ β))
    (hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2)) :
    (fun α ↦ reducibleVariance P Y (cbEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)) :=
  ((cbEstimator_asymptotic_bundle hB hβ hY_meas hω_meas hY hω hYω hω_indep
    hg_meas hg4).2 hshift).choose_spec.2.choose_spec.2.2

/-- Every `K`-Lipschitz estimator `g` automatically satisfies `MemLp g 4` and the `O(α^2)`
fourth-moment shift bound, yielding `RVar(CB_α(g)) = (4 σ^2 / (B α)) E‖Y - g(Y)‖^2 + O(1/(B √α))`.
-/
theorem isBigO_reducibleVariance_cbEstimator_of_lipschitz
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n B : ℕ}
    {θ : Euc n} {σ : ℝ} {K : ℝ≥0} (hB : 0 < B)
    {Y : Ω → Euc n} {ω : Fin B → Ω → Euc n} {g : Euc n → Euc n}
    (hY_meas : Measurable Y) (hω_meas : ∀ b, Measurable (ω b))
    (hY : HasLaw Y (normalMeansLaw θ σ) P) (hω : ∀ b, HasLaw (ω b) (normalMeansLaw 0 σ) P)
    (hYω : IndepFun Y (fun x b ↦ ω b x) P) (hω_indep : iIndepFun ω P)
    (hg_lip : LipschitzWith K g) :
    (fun α ↦ reducibleVariance P Y (cbEstimator σ α Y ω g) -
      (4 * σ ^ 2 / ((B : ℝ) * α)) * ∫ y, ‖y - g y‖ ^ 2 ∂normalMeansLaw θ σ)
      =O[𝓝[>] 0] (fun α ↦ 1 / ((B : ℝ) * Real.sqrt α)) := by
  have hg_meas : Measurable g := hg_lip.continuous.measurable
  have hg4_all (α : ℝ) : MemLp g 4 (elevatedNormalLaw θ σ α) := by
    have hid : MemLp (id : Euc n → Euc n) 4 (elevatedNormalLaw θ σ α) :=
      IsGaussian.memLp_id _ (4 : ℕ) (by simp)
    have hlin : MemLp (fun y : Euc n ↦ ‖g 0‖ + (K : ℝ) * ‖y‖) 4 (elevatedNormalLaw θ σ α) :=
      (memLp_const ‖g 0‖).add (hid.norm.const_mul (K : ℝ))
    refine MemLp.mono hlin hg_meas.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hd := hg_lip.dist_le_mul y 0; rw [dist_eq_norm, dist_zero_right] at hd
    rw [Real.norm_of_nonneg (by positivity)]; linarith [norm_sub_norm_le (g y) (g 0)]
  have hshift : (fun α : ℝ ↦ ∫ p : Euc n × Euc n, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
      ∂((normalMeansLaw θ σ).prod (normalMeansLaw 0 σ))) =O[𝓝[>] 0] (fun α ↦ α ^ 2) := by
    let Q := (normalMeansLaw θ σ).prod (normalMeansLaw (n := n) 0 σ)
    let Mz4 := ∫ p : Euc n × Euc n, ‖p.2‖ ^ 4 ∂Q
    have hp2_4 : Integrable (fun p : Euc n × Euc n ↦ ‖p.2‖ ^ 4) Q :=
      (MeasureTheory.measurePreserving_snd.hasLaw.memLp
        (IsGaussian.memLp_id _ (4 : ℕ) (by simp))).integrable_norm_pow (p := 4) (by norm_num)
    rw [Asymptotics.isBigO_iff]
    refine ⟨(K : ℝ) ^ 4 * Mz4, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with α (hα0 : 0 < α)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
      Real.norm_of_nonneg (sq_nonneg α),
      show (K : ℝ) ^ 4 * Mz4 * α ^ 2 = ((K : ℝ) ^ 4 * α ^ 2) * Mz4 by ring,
      show ((K : ℝ) ^ 4 * α ^ 2) * Mz4 =
        ∫ p : Euc n × Euc n, ((K : ℝ) ^ 4 * α ^ 2) * ‖p.2‖ ^ 4 ∂Q from
        (integral_const_mul _ _).symm]
    have hg0 : MemLp g 4 (normalMeansLaw θ σ) := by simpa using hg4_all 0
    have hlhs_int := (((MeasureTheory.measurePreserving_fst (μ := normalMeansLaw θ σ)
        (ν := normalMeansLaw (n := n) 0 σ)).hasLaw.memLp_fun_comp hg0).sub
      ((hasLaw_prod_bootstrap_local θ σ hα0.le).memLp_fun_comp (hg4_all α))).integrable_norm_pow
      (p := 4) (by norm_num)
    refine integral_mono_ae hlhs_int (hp2_4.const_mul _) (.of_forall fun p ↦ ?_)
    dsimp only
    have hd := hg_lip.dist_le_mul p.1 (p.1 + Real.sqrt α • p.2)
    rw [dist_eq_norm, dist_eq_norm, show p.1 - (p.1 + Real.sqrt α • p.2) = -(Real.sqrt α • p.2)
      by abel, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α)] at hd
    calc
      ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 4
        ≤ ((K : ℝ) * (Real.sqrt α * ‖p.2‖)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hd 4
      _ = ((K : ℝ) ^ 4 * α ^ 2) * ‖p.2‖ ^ 4 := by
          rw [mul_pow, mul_pow, show Real.sqrt α ^ 4 = (Real.sqrt α ^ 2) ^ 2 by ring,
            Real.sq_sqrt hα0.le]; ring
  exact isBigO_reducibleVariance_cbEstimator_of_shift_fourthMoment hB zero_lt_one hY_meas hω_meas
    hY hω hYω hω_indep hg_meas (hg4_all 1) hshift

private lemma measurePreserving_eval_zero_euc1 :
    MeasurePreserving (fun y : Euc 1 ↦ y 0) (normalMeansLaw 0 1) (gaussianReal 0 1) := by
  rw [normalMeansLaw_def]
  simpa using ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : Euc 1)) (Matrix.PosSemidef.one.smul (sq_nonneg (1 : ℝ))) (i := (0 : Fin 1))

private lemma gaussianPDFReal_anti_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    gaussianPDFReal 0 1 v ≤ gaussianPDFReal 0 1 u := by
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  simp only [sub_zero, NNReal.coe_one, mul_one]; linarith [pow_le_pow_left₀ hu huv 2]

/-- Step-function counterexample to `E‖g(Y) - g(Y^*)‖^2 = O(α)` under fourth-moment integrability
alone: on `Euc 1` with `θ = 0` and `σ = 1`, the bounded indicator `g(y) = 1_{[0, ∞)}(y_0) e_0`
belongs to `L⁴(elevatedNormalLaw 0 1 β)` for every `β > 0`, yet `E‖g(Y) - g(Y + √α ω)‖^2` has
order `Θ(√α)` and is not `O(α)` as `α → 0⁺`. -/
theorem not_isBigO_shift_sq_step :
    let g : Euc 1 → Euc 1 := fun y ↦ (if 0 ≤ y 0 then (1 : ℝ) else 0) • EuclideanSpace.single 0 1
    Measurable g ∧ (∀ β > 0, MemLp g 4 (elevatedNormalLaw 0 1 β)) ∧
      ¬ ((fun α : ℝ ↦ ∫ p : Euc 1 × Euc 1, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2
        ∂((normalMeansLaw 0 1).prod (normalMeansLaw 0 1))) =O[𝓝[>] 0] (fun α ↦ α)) := by
  intro g
  have hg_meas : Measurable g :=
    (Measurable.ite
      (measurableSet_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable)
      measurable_const measurable_const).smul_const _
  have hg_bdd (y : Euc 1) : ‖g y‖ ≤ 1 := by dsimp only [g]; split_ifs <;> simp
  refine ⟨hg_meas, fun β _ ↦ MemLp.of_bound hg_meas.aestronglyMeasurable 1 (.of_forall hg_bdd), ?_⟩
  intro hBigO
  let Q := (normalMeansLaw (0 : Euc 1) 1).prod (normalMeansLaw (0 : Euc 1) 1)
  let γ := gaussianReal 0 1
  have hmp_prod : MeasurePreserving (fun p : Euc 1 × Euc 1 ↦ (p.1 0, p.2 0)) Q (γ.prod γ) :=
    measurePreserving_eval_zero_euc1.prod measurePreserving_eval_zero_euc1
  have hpdf_pos (b : ℝ) : 0 < gaussianPDFReal 0 1 b :=
    ProbabilityTheory.gaussianPDFReal_pos 0 (1 : ℝ≥0) b one_ne_zero
  have hγ_real (s : Set ℝ) (hs : MeasurableSet s) :
      γ.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal
        (setIntegral_nonneg hs fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
  have hIoo_pos : gaussianPDFReal 0 1 2 ≤ γ.real (Set.Ioo (-2) (-1)) := by
    rw [hγ_real _ measurableSet_Ioo]
    calc
      gaussianPDFReal 0 1 2 = ∫ _ in Set.Ioo (-2 : ℝ) (-1), gaussianPDFReal 0 1 2 := by
            rw [setIntegral_const, Real.volume_real_Ioo]; norm_num
      _ ≤ ∫ x in Set.Ioo (-2 : ℝ) (-1), gaussianPDFReal 0 1 x := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioo
              fun x hx ↦ ?_
            rw [show gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 (-x) by
              simp [ProbabilityTheory.gaussianPDFReal_def]]
            exact gaussianPDFReal_anti_nonneg (by linarith [hx.2]) (by linarith [hx.1])
  have hlower (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
      (gaussianPDFReal 0 1 1 * gaussianPDFReal 0 1 2) * Real.sqrt α ≤
        ∫ p : Euc 1 × Euc 1, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 ∂Q := by
    have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα.1
    have hsq_le1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt hα.2.le
    have hIcc_lb : Real.sqrt α * gaussianPDFReal 0 1 1 ≤ γ.real (Set.Icc 0 (Real.sqrt α)) := by
      rw [hγ_real _ measurableSet_Icc]
      calc
        Real.sqrt α * gaussianPDFReal 0 1 1
          = ∫ _ in Set.Icc (0 : ℝ) (Real.sqrt α), gaussianPDFReal 0 1 1 := by
              rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hsq_pos.le,
                smul_eq_mul]
        _ ≤ ∫ x in Set.Icc (0 : ℝ) (Real.sqrt α), gaussianPDFReal 0 1 x :=
              setIntegral_mono_on (integrableOn_const (by simp))
                (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
                fun x hx ↦ gaussianPDFReal_anti_nonneg hx.1 (hx.2.trans hsq_le1)
    let E : Set (Euc 1 × Euc 1) :=
      (fun p : Euc 1 × Euc 1 ↦ (p.1 0, p.2 0)) ⁻¹' (Set.Icc 0 (Real.sqrt α) ×ˢ Set.Ioo (-2) (-1))
    have hE_meas : MeasurableSet E :=
      (measurableSet_Icc.prod measurableSet_Ioo).preimage hmp_prod.measurable
    have hQ_E : Q.real E = γ.real (Set.Icc 0 (Real.sqrt α)) * γ.real (Set.Ioo (-2) (-1)) := by
      rw [hmp_prod.measureReal_preimage
        (measurableSet_Icc.prod measurableSet_Ioo).nullMeasurableSet, measureReal_def,
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have h1_on_E (p : Euc 1 × Euc 1) (hp : p ∈ E) :
        (1 : ℝ) ≤ ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 := by
      rcases hp with ⟨hy, hz⟩
      have hneg : ¬ 0 ≤ (p.1 + Real.sqrt α • p.2) 0 := not_le.mpr (by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hy.2, hz.2, hsq_pos])
      have hg1 : g p.1 = EuclideanSpace.single 0 1 := by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.1 h, one_smul]
      have hg2 : g (p.1 + Real.sqrt α • p.2) = 0 := by
        dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, zero_smul]
      simp [hg1, hg2]
    have hint : Integrable (fun p : Euc 1 × Euc 1 ↦ ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2) Q :=
      Integrable.of_bound
        (((hg_meas.comp measurable_fst).sub
          (hg_meas.comp (measurable_fst.add ((measurable_const_smul _).comp measurable_snd)))).norm
          |>.pow_const 2).aestronglyMeasurable 4
        (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_sub_le (g p.1) (g (p.1 + Real.sqrt α • p.2)), hg_bdd p.1,
            hg_bdd (p.1 + Real.sqrt α • p.2), norm_nonneg (g p.1 - g (p.1 + Real.sqrt α • p.2))])
    calc
      (gaussianPDFReal 0 1 1 * gaussianPDFReal 0 1 2) * Real.sqrt α
        = (Real.sqrt α * gaussianPDFReal 0 1 1) * gaussianPDFReal 0 1 2 := by ring
      _ ≤ γ.real (Set.Icc 0 (Real.sqrt α)) * γ.real (Set.Ioo (-2) (-1)) :=
          mul_le_mul hIcc_lb hIoo_pos (hpdf_pos 2).le measureReal_nonneg
      _ = ∫ _ in E, (1 : ℝ) ∂Q := by rw [setIntegral_const, smul_eq_mul, mul_one, hQ_E]
      _ ≤ ∫ p in E, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 ∂Q :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hE_meas
            h1_on_E
      _ ≤ ∫ p, ‖g p.1 - g (p.1 + Real.sqrt α • p.2)‖ ^ 2 ∂Q :=
          setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _)
  obtain ⟨C, hC_ev⟩ := hBigO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hC_ev
  let c := gaussianPDFReal 0 1 1 * gaussianPDFReal 0 1 2
  have hc_pos : 0 < c := mul_pos (hpdf_pos 1) (hpdf_pos 2)
  let M := max C 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let α₀ := min (min 1 δ / 2) ((c / (2 * M)) ^ 2)
  have hα₀_pos : 0 < α₀ := lt_min (half_pos (lt_min zero_lt_one hδ_pos)) (by positivity)
  have hα₀_lt1 : α₀ < 1 := (min_le_left _ _).trans_lt
    ((half_lt_self (lt_min zero_lt_one hδ_pos)).trans_le (min_le_left _ _))
  have hα₀_ltδ : α₀ < δ := (min_le_left _ _).trans_lt
    ((half_lt_self (lt_min zero_lt_one hδ_pos)).trans_le (min_le_right _ _))
  have h1 := hlower α₀ ⟨hα₀_pos, hα₀_lt1⟩
  have h2 := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hα₀_pos]; exact hα₀_ltδ) hα₀_pos
  have hnn : 0 ≤ ∫ p : Euc 1 × Euc 1, ‖g p.1 - g (p.1 + Real.sqrt α₀ • p.2)‖ ^ 2 ∂Q :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hα₀_pos.le] at h2
  have h3 : c * Real.sqrt α₀ ≤ M * α₀ :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hα₀_pos.le))
  have hsq_le : Real.sqrt α₀ ≤ c / (2 * M) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hmul : M * α₀ ≤ (c / 2) * Real.sqrt α₀ := by
    calc
      M * α₀ = (M * Real.sqrt α₀) * Real.sqrt α₀ := by
        rw [mul_assoc, Real.mul_self_sqrt hα₀_pos.le]
      _ ≤ (M * (c / (2 * M))) * Real.sqrt α₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hM_pos.le)
            (Real.sqrt_nonneg _)
      _ = (c / 2) * Real.sqrt α₀ := by field_simp [hM_pos.ne']
  nlinarith [Real.sqrt_pos.mpr hα₀_pos]

/-- Erratum witness for Appendix E.2 (`paper_revised_toarxiv.tex`, line 2286): at `n = 2`,
`σ = 1`, `α = 1`, `g = 0`, and `y = e₀`, the true conditional variance of
`c(z) = (2 / √α) ⟪z, y - g(y)⟫` equals `4 σ² ‖y - g(y)‖² / α = 4`, whereas the displayed
`4 n σ² ‖y - g(y)‖² / α` equals `8`. -/
theorem appE2_var_c_extra_n_ne :
    let y : Euc 2 := EuclideanSpace.single 0 1
    let g : Euc 2 → Euc 2 := 0
    Var[fun z : Euc 2 ↦ (2 / Real.sqrt 1) * ⟪z, y - g y⟫; normalMeansLaw 0 1] = 4 ∧
      (4 * (2 : ℝ) * (1 : ℝ) ^ 2 / 1) * ‖y - g y‖ ^ 2 = 8 ∧
      Var[fun z : Euc 2 ↦ (2 / Real.sqrt 1) * ⟪z, y - g y⟫; normalMeansLaw 0 1] ≠
        (4 * (2 : ℝ) * (1 : ℝ) ^ 2 / 1) * ‖y - g y‖ ^ 2 := by
  intro y g
  have hnorm : ‖y - g y‖ = 1 := by simp [y, g, PiLp.norm_single]
  have hvar : Var[fun z : Euc 2 ↦ (2 / Real.sqrt 1) * ⟪z, y - g y⟫; normalMeansLaw 0 1] = 4 := by
    rw [variance_const_mul, variance_inner_normalMeansLaw_zero, hnorm]
    norm_num
  have hrhs : (4 * (2 : ℝ) * (1 : ℝ) ^ 2 / 1) * ‖y - g y‖ ^ 2 = 8 := by rw [hnorm]; norm_num
  exact ⟨hvar, hrhs, by rw [hvar, hrhs]; norm_num⟩

end Papers.arxiv_2111_09447
