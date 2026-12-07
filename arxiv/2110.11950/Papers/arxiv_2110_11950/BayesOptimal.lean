module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Javanmard and Mohammad Mehrabi, "Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff", arXiv:2110.11950 (v2), https://arxiv.org/abs/2110.11950.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2110_11950.Defs

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bayes-Optimal Binary Classifiers for Latent GMM and GLM (`arXiv:2110.11950`)

This module formalizes the Bayes-optimal classifier optimality theorem (`\label{propo: bayes}`)
and its specialization to the latent GMM and GLM (`\label{coro: optimals}`) from
Adel Javanmard and Mohammad Mehrabi, *"Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff"* (`arXiv:2110.11950v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results
- `bayesOptimalClassifier`, `bayesOptimalClassifier_standardRisk_le` (`\label{propo: bayes}`).
- `gmmCondProb`, `gmmBayesClassifier`, `gmm_condKernel_real_one_ae_eq`,
  `gmmBayesClassifier_standardRisk_le` (`\label{coro: optimals}`).
- `glmCondProb`, `glmBayesClassifier`, `glm_condKernel_real_one_ae_eq`,
  `glmBayesClassifier_standardRisk_le` (`\label{coro: optimals}`).
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix

namespace Papers.arxiv_2110_11950

/-! ### General Bayes-optimal classifier (`\label{propo: bayes}`) -/

/-- Bayes-optimal decision rule associated with a conditional class-one probability function
`η : E → ℝ`, returning `1` when `η x > 1 / 2` and `-1` when `η x ≤ 1 / 2`. -/
@[expose] noncomputable def bayesOptimalClassifier {E : Type*} (η : E → ℝ) (x : E) : ℝ :=
  binarySign (η x - 1 / 2)

/-- Definitional unfolding of `bayesOptimalClassifier`. -/
theorem bayesOptimalClassifier_def {E : Type*} (η : E → ℝ) :
    bayesOptimalClassifier η = fun x ↦ binarySign (η x - 1 / 2) := rfl

@[simp] theorem bayesOptimalClassifier_apply {E : Type*} (η : E → ℝ) (x : E) :
    bayesOptimalClassifier η x = binarySign (η x - 1 / 2) := rfl

/-- Every output of `bayesOptimalClassifier` lies in `{1, -1}`. -/
theorem bayesOptimalClassifier_mem {E : Type*} (η : E → ℝ) (x : E) :
    bayesOptimalClassifier η x = 1 ∨ bayesOptimalClassifier η x = -1 := binarySign_mem _

/-- `bayesOptimalClassifier η` is measurable whenever `η` is measurable. -/
@[fun_prop] theorem measurable_bayesOptimalClassifier {E : Type*} [MeasurableSpace E]
    {η : E → ℝ} (hη : Measurable η) : Measurable (bayesOptimalClassifier η) :=
  measurable_binarySign.comp (hη.sub measurable_const)

/-- `bayesOptimalClassifier` respects almost-everywhere equality of `η`. -/
theorem bayesOptimalClassifier_congr_ae {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {η₁ η₂ : E → ℝ} (hη : η₁ =ᵐ[μ] η₂) :
    bayesOptimalClassifier η₁ =ᵐ[μ] bayesOptimalClassifier η₂ :=
  hη.mono fun _ hx ↦ by simp only [bayesOptimalClassifier_apply, hx]

/-- Pointwise dominance inequality for Bayes thresholding (`\label{propo: bayes}`):
`(2 * η x - 1) * (1_{x ∈ B} - 1_{η x ≤ 1/2}) ≥ 0`. -/
theorem bayes_pointwise_nonneg {E : Type*} (η : E → ℝ) (B : Set E) (x : E) :
    0 ≤ (2 * η x - 1) * (B.indicator (fun _ ↦ (1 : ℝ)) x -
      {y : E | η y ≤ 1 / 2}.indicator (fun _ ↦ (1 : ℝ)) x) := by
  by_cases hB : x ∈ B <;> by_cases hη : η x ≤ 1 / 2 <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_ofPred_eq,
      hB, hη, not_false_eq_true] <;> linarith

private lemma condKernel_ae_mem_one_neg_one {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    ∀ᵐ x ∂P.fst, ∀ᵐ y ∂(P.condKernel x), y = 1 ∨ y = -1 := by
  have hS : MeasurableSet {q : E × ℝ | ¬ (q.2 = 1 ∨ q.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  have hPS := ae_iff.mp hy
  rw [← P.disintegrate P.condKernel, Measure.compProd_apply hS] at hPS
  exact ((lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mp hPS).mono
    fun _ hx ↦ ae_iff.mpr hx

private lemma condKernel_real_neg_one {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    ∀ᵐ x ∂P.fst, (P.condKernel x).real {-1} = 1 - (P.condKernel x).real {1} := by
  filter_upwards [condKernel_ae_mem_one_neg_one P hy] with x hx
  have h1 : (P.condKernel x).real ({(1 : ℝ)} ∪ {-1}) = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1)))).mp
      (measure_mono_null (fun _ h ↦ h) (ae_iff.mp hx)), ENNReal.toReal_one]
  rw [measureReal_union (by rw [Set.disjoint_singleton]; norm_num)
    (measurableSet_singleton (-1))] at h1; linarith

private lemma measureReal_prod_eq_integral_condKernel {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P]
    {s : Set E} (hs : MeasurableSet s) {t : Set ℝ} (ht : MeasurableSet t) :
    P.real (s ×ˢ t) = ∫ x, s.indicator (fun x ↦ (P.condKernel x).real t) x ∂P.fst := by
  rw [measureReal_def, ← Measure.setLIntegral_condKernel_eq_measure_prod hs ht,
    integral_indicator hs, ← integral_toReal (Kernel.measurable_coe P.condKernel ht).aemeasurable
      (ae_of_all _ fun _ ↦ prob_le_one.trans_lt ENNReal.one_lt_top)]; rfl

/-- Conditional-risk representation of `standardRisk` (`\label{propo: bayes}`):
`standardRisk P h = ∫ x, 1_{h x ≠ 1} * (2 * η x - 1) + (1 - η x) ∂P.fst`
where `η x = (P.condKernel x).real {1}`. -/
theorem standardRisk_eq_integral_condKernel {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1)
    {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk P h =
      ∫ x, ({y : E | h y = 1}ᶜ.indicator (fun y ↦ 2 * (P.condKernel y).real {1} - 1) x +
        (1 - (P.condKernel x).real {1})) ∂P.fst := by
  let A : Set E := {y : E | h y = 1}
  have hA : MeasurableSet A := hm (measurableSet_singleton 1)
  have hS : {q : E × ℝ | h q.1 * q.2 ≤ 0} =ᵐ[P] ((Aᶜ ×ˢ {1}) ∪ (A ×ˢ {-1}) : Set (E × ℝ)) := by
    filter_upwards [hy] with q hq
    rcases hh q.1 with h1 | h1 <;> rcases hq with h2 | h2 <;> simp [A, h1, h2] <;> norm_num
  have hdisj : Disjoint (Aᶜ ×ˢ ({1} : Set ℝ)) (A ×ˢ ({-1} : Set ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 h2.1
  rw [standardRisk_def, measureReal_congr hS,
    measureReal_union hdisj (hA.prod (measurableSet_singleton (-1))),
    measureReal_prod_eq_integral_condKernel P hA.compl (measurableSet_singleton 1),
    measureReal_prod_eq_integral_condKernel P hA (measurableSet_singleton (-1))]
  have h_ae : (fun x ↦ A.indicator (fun x ↦ (P.condKernel x).real {-1}) x) =ᵐ[P.fst]
      fun x ↦ A.indicator (fun x ↦ 1 - (P.condKernel x).real {1}) x :=
    (condKernel_real_neg_one P hy).mono fun x hx ↦ by by_cases hxA : x ∈ A <;> simp [hxA, hx]
  have hη_meas : Measurable (fun x ↦ (P.condKernel x).real {1}) :=
    (Kernel.measurable_coe P.condKernel (measurableSet_singleton 1)).ennreal_toReal
  have hint_ind : ∀ (B : Set E) (u : E → ℝ), MeasurableSet B → Measurable u →
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) → Integrable (B.indicator u) P.fst := fun B u hB hu hbd ↦
    Integrable.of_bound (hu.indicator hB).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [hx, Set.indicator_of_mem, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hbd x).1], (hbd x).2⟩
      · simp [hx])
  rw [integral_congr_ae h_ae, ← integral_add
    (hint_ind Aᶜ _ hA.compl hη_meas fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (hint_ind A _ hA (hη_meas.const_sub 1) fun x ↦ ⟨sub_nonneg.mpr measureReal_le_one,
      by linarith [show 0 ≤ (P.condKernel x).real {1} from measureReal_nonneg]⟩)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [A, hx]; ring

/-- Optimality of the Bayes-optimal classifier (`\label{propo: bayes}`): among all measurable
classifiers `h : E → {±1}`, `bayesOptimalClassifier (fun x ↦ (P.condKernel x).real {1})`
attains the minimum standard risk. -/
theorem bayesOptimalClassifier_standardRisk_le {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1)
    {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk P (bayesOptimalClassifier (fun x ↦ (P.condKernel x).real {1})) ≤
      standardRisk P h := by
  let η : E → ℝ := fun x ↦ (P.condKernel x).real {1}
  have hη_meas : Measurable η :=
    (Kernel.measurable_coe P.condKernel (measurableSet_singleton 1)).ennreal_toReal
  rw [standardRisk_eq_integral_condKernel P hy (measurable_bayesOptimalClassifier hη_meas)
      (bayesOptimalClassifier_mem η), standardRisk_eq_integral_condKernel P hy hm hh]
  have hset_star : {y : E | bayesOptimalClassifier η y = 1}ᶜ = {y : E | η y ≤ 1 / 2} := by
    ext y; simp [bayesOptimalClassifier_apply, binarySign_eq_one_iff]
  have hint_fn : ∀ {B : Set E}, MeasurableSet B →
      Integrable (fun x ↦ B.indicator (fun y ↦ 2 * η y - 1) x + (1 - η x)) P.fst := fun {B} hB ↦
    Integrable.of_bound ((((hη_meas.const_mul 2).sub_const 1).indicator hB).add
      (hη_meas.const_sub 1)).aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
      have h0 : 0 ≤ η x := measureReal_nonneg; have h1 : η x ≤ 1 := measureReal_le_one
      rw [Real.norm_eq_abs, abs_le]
      by_cases hx : x ∈ B <;> simp [hx] <;> constructor <;> linarith)
  rw [hset_star]
  refine integral_mono (hint_fn (hη_meas measurableSet_Iic))
    (hint_fn (hm (measurableSet_singleton 1)).compl) fun x ↦ add_le_add ?_ le_rfl
  have hineq := bayes_pointwise_nonneg η {y : E | h y = 1}ᶜ x
  by_cases hx1 : x ∈ {y : E | h y = 1}ᶜ <;> by_cases hx2 : η x ≤ 1 / 2 <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_ofPred_eq,
      hx1, hx2, not_false_eq_true] at hineq ⊢ <;> linarith

/-- Bayes-optimality for any `η : E → ℝ` agreeing `P.fst`-almost everywhere with
`(P.condKernel ·).real {1}`. -/
theorem bayesOptimalClassifier_standardRisk_le_of_ae {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1)
    {η : E → ℝ} (hη : η =ᵐ[P.fst] fun x ↦ (P.condKernel x).real {1})
    {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk P (bayesOptimalClassifier η) ≤ standardRisk P h := by
  rw [standardRisk_congr_ae P (bayesOptimalClassifier_congr_ae hη)]
  exact bayesOptimalClassifier_standardRisk_le P hy hm hh

/-- Bayes-optimality whenever a finite kernel `κ` disintegrates `P = P.fst ⊗ₘ κ`. -/
theorem bayesOptimalClassifier_standardRisk_le_of_compProd {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1)
    (κ : ProbabilityTheory.Kernel E ℝ) [ProbabilityTheory.IsFiniteKernel κ]
    (hκ : P = P.fst ⊗ₘ κ) {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk P (bayesOptimalClassifier (fun x ↦ (κ x).real {1})) ≤ standardRisk P h :=
  bayesOptimalClassifier_standardRisk_le_of_ae P hy
    ((ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hκ).mono fun _ hx ↦ by simp [hx])
    hm hh

/-! ### Shared manifold inversion and Bernoulli helpers -/

private lemma leftInv_coordMap_toEuclideanLin {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (z : EuclideanSpace ℝ (Fin k)) :
    ((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ)
      (coordMap φ (W.toEuclideanLin z))) = z := by
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
  rw [coordInv_coordMap hφ hc0 hc, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.toLpLin_one 2, LinearMap.id_apply]

private lemma bernoulli_coe_apply {p : unitInterval} {s : Set ℝ} (hs : MeasurableSet s) :
    Ber((1 : ℝ), -1, p) s = ENNReal.ofReal (p : ℝ) * s.indicator 1 (1 : ℝ) +
      ENNReal.ofReal (1 - (p : ℝ)) * s.indicator 1 (-1 : ℝ) := by
  rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]; simp only [smul_eq_mul]

private lemma setLIntegral_ofReal_const_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : ℝ} (ha : 0 ≤ a) {f : α → ℝ} (hf : Measurable f) {s : Set α} (hs : MeasurableSet s) :
    ∫⁻ z in s, ENNReal.ofReal (a * f z) ∂μ =
      ENNReal.ofReal a * (μ.withDensity fun z ↦ ENNReal.ofReal (f z)) s := by
  rw [withDensity_apply _ hs, ← lintegral_const_mul _ hf.ennreal_ofReal]
  exact setLIntegral_congr_fun hs fun _ _ ↦ ENNReal.ofReal_mul ha

private lemma measurable_bernoulliKernel {E : Type*} [MeasurableSpace E] {p : E → unitInterval}
    (hp : Measurable fun x ↦ (p x : ℝ)) :
    Measurable fun x ↦ (Ber((1 : ℝ), -1, p x) : Measure ℝ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [bernoulli_coe_apply hs]
  exact ((ENNReal.measurable_ofReal.comp hp).mul measurable_const).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub hp)).mul measurable_const)

private lemma measure_eq_of_measureReal_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ {s : Set α}, MeasurableSet s → μ.real s = ν.real s) : μ = ν := by
  ext s hs
  exact (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm.trans
    ((congrArg ENNReal.ofReal (h hs)).trans (ENNReal.ofReal_toReal (measure_ne_top ν s)))

/-! ### Bayes-optimal classifier for the latent GMM (`\label{coro: optimals}`) -/

section GMMBayesOptimal
open TauCeti.Probability

/-- Conditional class-one probability `P(y = 1 | x)` under the latent Gaussian mixture model
(`\label{eq: tmp13}`). -/
@[expose] noncomputable def gmmCondProb {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + Real.exp (-2 * ⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ +
    Real.log ((1 - (π : ℝ)) / (π : ℝ))))⁻¹

/-- Definitional unfolding of `gmmCondProb`. -/
theorem gmmCondProb_def {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) : gmmCondProb π W φ μ = fun x ↦
    (1 + Real.exp (-2 * ⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ +
      Real.log ((1 - (π : ℝ)) / (π : ℝ))))⁻¹ := rfl

@[simp] theorem gmmCondProb_apply {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    gmmCondProb π W φ μ x = (1 + Real.exp
      (-2 * ⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ +
      Real.log ((1 - (π : ℝ)) / (π : ℝ))))⁻¹ := rfl

theorem gmmCondProb_pos {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gmmCondProb π W φ μ x := by rw [gmmCondProb_apply]; positivity

theorem gmmCondProb_lt_one {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    gmmCondProb π W φ μ x < 1 :=
  gmmCondProb_apply π W φ μ x ▸ inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

theorem gmmCondProb_mem_unitInterval {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    gmmCondProb π W φ μ x ∈ unitInterval :=
  ⟨(gmmCondProb_pos π W φ μ x).le, (gmmCondProb_lt_one π W φ μ x).le⟩

@[fun_prop] theorem measurable_gmmCondProb {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) :
    Measurable (gmmCondProb π W φ μ) :=
  (measurable_const.add ((((continuous_id.inner continuous_const).measurable.comp
    (measurable_coordMap (measurable_coordInv hφ hc0 hc) d)).const_mul _).add
    measurable_const).exp).inv

/-- Bayes-optimal classifier for the latent Gaussian mixture model (`\label{coro: optimals}`). -/
@[expose] noncomputable def gmmBayesClassifier {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  binarySign (⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
    Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)

/-- Definitional unfolding of `gmmBayesClassifier`. -/
theorem gmmBayesClassifier_def {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) : gmmBayesClassifier π W φ μ = fun x ↦
    binarySign (⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
      Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2) := rfl

@[simp] theorem gmmBayesClassifier_apply {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : gmmBayesClassifier π W φ μ x = binarySign
      (⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
      Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2) := rfl

/-- Every output of `gmmBayesClassifier` lies in `{1, -1}`. -/
theorem gmmBayesClassifier_mem {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    gmmBayesClassifier π W φ μ x = 1 ∨ gmmBayesClassifier π W φ μ x = -1 := binarySign_mem _

@[fun_prop] theorem measurable_gmmBayesClassifier {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) :
    Measurable (gmmBayesClassifier π W φ μ) :=
  measurable_binarySign.comp (((continuous_id.inner continuous_const).measurable.comp
    (measurable_coordMap (measurable_coordInv hφ hc0 hc) d)).sub measurable_const)

private lemma binarySign_logistic_sub_half (t q : ℝ) :
    binarySign ((1 + Real.exp (-2 * t + q))⁻¹ - 1 / 2) = binarySign (t - q / 2) := by
  by_cases h : 0 < t - q / 2
  · have : Real.exp (-2 * t + q) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [binarySign_pos h, binarySign_pos (by
      rw [sub_pos, inv_eq_one_div, lt_div_iff₀ (by positivity)]; linarith)]
  · have : 1 ≤ Real.exp (-2 * t + q) := Real.one_le_exp (by linarith [not_lt.mp h])
    rw [binarySign_nonpos (not_lt.mp h), binarySign_nonpos (by
      rw [sub_nonpos, inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith)]

/-- `bayesOptimalClassifier (gmmCondProb π W φ μ)` agrees everywhere with
`gmmBayesClassifier π W φ μ`. -/
theorem bayesOptimalClassifier_gmmCondProb {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) :
    bayesOptimalClassifier (gmmCondProb π W φ μ) = gmmBayesClassifier π W φ μ := by
  ext x; exact binarySign_logistic_sub_half _ _

private noncomputable def gmmCondKernel {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ⟨fun x ↦ Ber((1 : ℝ), -1, ⟨gmmCondProb π W φ μ x, gmmCondProb_mem_unitInterval π W φ μ x⟩),
    measurable_bernoulliKernel (measurable_gmmCondProb π W hφ hc0 hc μ)⟩

private instance instIsMarkovKernelGmmCondKernel {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.IsMarkovKernel (gmmCondKernel π W hφ hc0 hc μ) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (Ber((1 : ℝ), -1, _)); infer_instance⟩

private lemma multivariateGaussianPDFReal_neg_mean {k : ℕ} (μ z : EuclideanSpace ℝ (Fin k)) :
    multivariateGaussianPDFReal (-μ) (1 : Matrix (Fin k) (Fin k) ℝ) z = Real.exp (-2 * ⟪z, μ⟫) *
      multivariateGaussianPDFReal μ (1 : Matrix (Fin k) (Fin k) ℝ) z := by
  simp only [multivariateGaussianPDFReal_def, inv_one, Matrix.toLpLin_one 2, LinearMap.id_apply,
    sub_neg_eq_add]
  have h1 : ⟪z + μ, z + μ⟫ = ⟪z, z⟫ + 2 * ⟪z, μ⟫ + ⟪μ, μ⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm μ z]; ring
  have h2 : ⟪z - μ, z - μ⟫ = ⟪z, z⟫ - 2 * ⟪z, μ⟫ + ⟪μ, μ⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm μ z]; ring
  rw [show -⟪z + μ, z + μ⟫ / 2 = -2 * ⟪z, μ⟫ + (-⟪z - μ, z - μ⟫ / 2) by linarith,
    Real.exp_add]; ring

private lemma gmmJointMeasure_eq_compProd {d k : ℕ} (π : unitInterval) (hπ0 : 0 < (π : ℝ))
    (hπ1 : (π : ℝ) < 1) (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    (μ : EuclideanSpace ℝ (Fin k)) :
    gmmJointMeasure π W φ μ = (gmmJointMeasure π W φ μ).fst ⊗ₘ gmmCondKernel π W hφ hc0 hc μ := by
  have := isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable μ
  let G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ coordMap φ (W.toEuclideanLin z)
  have hG : Measurable G := (measurable_coordMap hφ.continuous.measurable d).comp
    (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  let ν₁ := multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)
  let ν₂ := multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)
  let νMix : Measure (EuclideanSpace ℝ (Fin k)) :=
    ENNReal.ofReal (π : ℝ) • ν₁ + ENNReal.ofReal (1 - (π : ℝ)) • ν₂
  let f₁ := multivariateGaussianPDFReal μ (1 : Matrix (Fin k) (Fin k) ℝ)
  let f₂ := multivariateGaussianPDFReal (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)
  let m : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (π : ℝ) * f₁ z + (1 - (π : ℝ)) * f₂ z
  have hf₁_nn : ∀ z, 0 ≤ f₁ z := multivariateGaussianPDFReal_nonneg μ 1
  have hf₂_nn : ∀ z, 0 ≤ f₂ z := multivariateGaussianPDFReal_nonneg (-μ) 1
  have hm_nn : ∀ z, 0 ≤ m z := fun z ↦
    add_nonneg (mul_nonneg π.2.1 (hf₁_nn z)) (mul_nonneg (sub_nonneg.mpr π.2.2) (hf₂_nn z))
  have hf₁_meas := measurable_multivariateGaussianPDFReal μ 1
  have hf₂_meas := measurable_multivariateGaussianPDFReal (-μ) 1
  have hm_meas : Measurable m := (hf₁_meas.const_mul _).add (hf₂_meas.const_mul _)
  have hν₁ : ν₁ = volume.withDensity fun z ↦ ENNReal.ofReal (f₁ z) := by
    simpa [ν₁, f₁, multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity .one μ
  have hν₂ : ν₂ = volume.withDensity fun z ↦ ENNReal.ofReal (f₂ z) := by
    simpa [ν₂, f₂, multivariateGaussianPDF_def] using
      multivariateGaussian_eq_withDensity .one (-μ)
  have hνMix : νMix = volume.withDensity fun z ↦ ENNReal.ofReal (m z) := by
    ext A hA
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hν₁, hν₂,
      ← setLIntegral_ofReal_const_mul volume π.2.1 hf₁_meas hA,
      ← setLIntegral_ofReal_const_mul volume (sub_nonneg.mpr π.2.2) hf₂_meas hA,
      ← lintegral_add_left (hf₁_meas.const_mul (π : ℝ)).ennreal_ofReal, withDensity_apply _ hA]
    refine setLIntegral_congr_fun hA fun z _ ↦ (ENNReal.ofReal_add
      (mul_nonneg π.2.1 (hf₁_nn z)) (mul_nonneg (sub_nonneg.mpr π.2.2) (hf₂_nn z))).symm
  have hgmm := gmmJointMeasure_eq π W hφ.continuous.measurable μ
  have hfst : (gmmJointMeasure π W φ μ).fst = νMix.map G := by
    ext A hA
    rw [Measure.fst_apply hA, Measure.map_apply hG hA, hgmm, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.map_apply (hG.prodMk measurable_const) (measurable_fst hA),
      Measure.map_apply (hG.prodMk measurable_const) (measurable_fst hA)]; rfl
  ext S hS
  let S₁ : Set (EuclideanSpace ℝ (Fin k)) := {z | (G z, (1 : ℝ)) ∈ S}
  let S₂ : Set (EuclideanSpace ℝ (Fin k)) := {z | (G z, (-1 : ℝ)) ∈ S}
  have hS₁ : MeasurableSet S₁ := (hG.prodMk measurable_const) hS
  have hS₂ : MeasurableSet S₂ := (hG.prodMk measurable_const) hS
  have hlhs : gmmJointMeasure π W φ μ S =
      ENNReal.ofReal (π : ℝ) * ν₁ S₁ + ENNReal.ofReal (1 - (π : ℝ)) * ν₂ S₂ := by
    rw [hgmm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (hG.prodMk measurable_const) hS,
      Measure.map_apply (hG.prodMk measurable_const) hS]; rfl
  rw [hlhs, Measure.compProd_apply hS, hfst,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hG]
  let q : ℝ := Real.log ((1 - (π : ℝ)) / (π : ℝ))
  have hq : (π : ℝ) * Real.exp q = 1 - (π : ℝ) := by
    rw [Real.exp_log (div_pos (sub_pos.mpr hπ1) hπ0)]; field_simp [hπ0.ne']
  let p₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 + Real.exp (-2 * ⟪z, μ⟫ + q))⁻¹
  have hp₀_eq : ∀ z, gmmCondProb π W φ μ (G z) = p₀ z := fun z ↦ by
    rw [gmmCondProb_apply, inner_pinv_mul_self_mulVec hW,
      leftInv_coordMap_toEuclideanLin hW hφ hc0 hc]
  have hp₀_mul : ∀ z, p₀ z * m z = (π : ℝ) * f₁ z := fun z ↦ by
    have hne : 1 + Real.exp (-2 * ⟪z, μ⟫ + q) ≠ 0 := by positivity
    have hm_eq : m z = (π : ℝ) * (1 + Real.exp (-2 * ⟪z, μ⟫ + q)) * f₁ z := by
      dsimp only [m, f₁, f₂]; rw [multivariateGaussianPDFReal_neg_mean μ z, ← mul_assoc, ← hq,
        mul_assoc (π : ℝ) (Real.exp q), mul_comm (Real.exp q), ← Real.exp_add]; ring
    dsimp only [p₀]; rw [hm_eq]; field_simp [hne]
  have h1p₀_mul : ∀ z, (1 - p₀ z) * m z = (1 - (π : ℝ)) * f₂ z := fun z ↦ by
    rw [sub_mul, one_mul, hp₀_mul z]; dsimp only [m]; ring
  have hker_eval : ∀ z, gmmCondKernel π W hφ hc0 hc μ (G z) (Prod.mk (G z) ⁻¹' S) =
      S₁.indicator (fun z ↦ ENNReal.ofReal (p₀ z)) z +
      S₂.indicator (fun z ↦ ENNReal.ofReal (1 - p₀ z)) z := fun z ↦ by
    change Ber((1 : ℝ), -1,
      ⟨gmmCondProb π W φ μ (G z), gmmCondProb_mem_unitInterval π W φ μ (G z)⟩) _ = _
    rw [bernoulli_coe_apply (measurable_prodMk_left hS), Subtype.coe_mk, hp₀_eq z]
    by_cases h1 : (G z, (1 : ℝ)) ∈ S <;> by_cases h2 : (G z, (-1 : ℝ)) ∈ S <;>
      simp [S₁, S₂, h1, h2]
  simp_rw [hker_eval]
  have hp₀_meas : Measurable p₀ := (measurable_const.add (((measurable_const.mul
    (continuous_id.inner continuous_const).measurable).add measurable_const).exp)).inv
  have hwd := lintegral_withDensity_eq_lintegral_mul volume hm_meas.ennreal_ofReal
    ((hp₀_meas.ennreal_ofReal.indicator hS₁).add
      ((hp₀_meas.const_sub 1).ennreal_ofReal.indicator hS₂))
  simp only [Pi.add_apply, Pi.mul_apply] at hwd; rw [hνMix, hwd]
  have h_integrand : (fun z ↦ ENNReal.ofReal (m z) *
      (S₁.indicator (fun z ↦ ENNReal.ofReal (p₀ z)) z +
        S₂.indicator (fun z ↦ ENNReal.ofReal (1 - p₀ z)) z)) =
      fun z ↦ S₁.indicator (fun z ↦ ENNReal.ofReal ((π : ℝ) * f₁ z)) z +
        S₂.indicator (fun z ↦ ENNReal.ofReal ((1 - (π : ℝ)) * f₂ z)) z := by
    ext z; rw [mul_add]; congr 1
    · by_cases hz : z ∈ S₁ <;>
        simp only [hz, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, mul_zero]
      rw [← ENNReal.ofReal_mul (hm_nn z), mul_comm (m z), hp₀_mul z]
    · by_cases hz : z ∈ S₂ <;>
        simp only [hz, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true, mul_zero]
      rw [← ENNReal.ofReal_mul (hm_nn z), mul_comm (m z), h1p₀_mul z]
  rw [h_integrand, lintegral_add_left ((hf₁_meas.const_mul _).ennreal_ofReal.indicator hS₁),
    lintegral_indicator hS₁, lintegral_indicator hS₂,
    hν₁, setLIntegral_ofReal_const_mul volume π.2.1 hf₁_meas hS₁,
    hν₂, setLIntegral_ofReal_const_mul volume (sub_nonneg.mpr π.2.2) hf₂_meas hS₂]

/-- Conditional distribution of `y = 1` given `x` under `gmmJointMeasure`
(`\label{eq: tmp13}`). -/
theorem gmm_condKernel_apply_one_ae_eq {d k : ℕ} (π : unitInterval) (hπ0 : 0 < (π : ℝ))
    (hπ1 : (π : ℝ) < 1) (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    (μ : EuclideanSpace ℝ (Fin k)) [IsFiniteMeasure (gmmJointMeasure π W φ μ)] :
    (fun x ↦ (gmmJointMeasure π W φ μ).condKernel x {1}) =ᵐ[(gmmJointMeasure π W φ μ).fst]
      fun x ↦ ENNReal.ofReal (gmmCondProb π W φ μ x) := by
  filter_upwards [ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (gmmCondKernel π W hφ hc0 hc μ)
    (gmmJointMeasure_eq_compProd π hπ0 hπ1 W hW hφ hc0 hc μ)] with x hx
  rw [← hx]
  change Ber((1 : ℝ), -1,
    ⟨gmmCondProb π W φ μ x, gmmCondProb_mem_unitInterval π W φ μ x⟩) {1} = _
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
    (by simp; norm_num), ← ENNReal.ofReal_coe_nnreal]; rfl

/-- Real-valued conditional class-one probability `P(y = 1 | x)` under `gmmJointMeasure`
(`\label{eq: tmp13}`). -/
theorem gmm_condKernel_real_one_ae_eq {d k : ℕ} (π : unitInterval) (hπ0 : 0 < (π : ℝ))
    (hπ1 : (π : ℝ) < 1) (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    (μ : EuclideanSpace ℝ (Fin k)) [IsFiniteMeasure (gmmJointMeasure π W φ μ)] :
    (fun x ↦ ((gmmJointMeasure π W φ μ).condKernel x).real {1}) =ᵐ[(gmmJointMeasure π W φ μ).fst]
      gmmCondProb π W φ μ := by
  filter_upwards [gmm_condKernel_apply_one_ae_eq π hπ0 hπ1 W hW hφ hc0 hc μ] with x hx
  rw [measureReal_def, hx, ENNReal.toReal_ofReal (gmmCondProb_pos π W φ μ x).le]

/-- Optimality of the GMM Bayes-optimal classifier (`\label{coro: optimals}`): under
`gmmJointMeasure π W φ μ`, `gmmBayesClassifier π W φ μ` attains the minimum standard risk
among all measurable `{±1}`-valued classifiers. -/
theorem gmmBayesClassifier_standardRisk_le {d k : ℕ} (π : unitInterval) (hπ0 : 0 < (π : ℝ))
    (hπ1 : (π : ℝ) < 1) (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    (μ : EuclideanSpace ℝ (Fin k)) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h)
    (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk (gmmJointMeasure π W φ μ) (gmmBayesClassifier π W φ μ) ≤
      standardRisk (gmmJointMeasure π W φ μ) h := by
  have := isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable μ
  rw [← bayesOptimalClassifier_gmmCondProb π W φ μ]
  exact bayesOptimalClassifier_standardRisk_le_of_ae (gmmJointMeasure π W φ μ)
    (ae_snd_gmmJointMeasure π W hφ.continuous.measurable μ)
    (gmm_condKernel_real_one_ae_eq π hπ0 hπ1 W hW hφ hc0 hc μ).symm hm hh

end GMMBayesOptimal

/-! ### Bayes-optimal classifier for the latent GLM (`\label{coro: optimals}`) -/

section GLMBayesOptimal

/-- Conditional class-one probability `P(y = 1 | x)` under the latent generalized linear model
(`\label{coro: optimals}`). -/
@[expose] noncomputable def glmCondProb {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫

/-- Definitional unfolding of `glmCondProb`. -/
theorem glmCondProb_def {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin k)) : glmCondProb W φ f β = fun x ↦
    f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ := rfl

@[simp] theorem glmCondProb_apply {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    glmCondProb W φ f β x =
      f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ := rfl

@[fun_prop] theorem measurable_glmCondProb {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Measurable f) (β : EuclideanSpace ℝ (Fin k)) :
    Measurable (glmCondProb W φ f β) :=
  hf.comp ((continuous_id.inner continuous_const).measurable.comp
    ((LinearMap.continuous_of_finiteDimensional _).measurable.comp
      (measurable_coordMap (measurable_coordInv hφ hc0 hc) d)))

/-- Bayes-optimal classifier for the latent generalized linear model
(`\label{coro: optimals}`). -/
@[expose] noncomputable def glmBayesClassifier {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  binarySign (f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ - 1 / 2)

/-- Definitional unfolding of `glmBayesClassifier`. -/
theorem glmBayesClassifier_def {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) : glmBayesClassifier W φ f β = fun x ↦
    binarySign (f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ - 1 / 2) := rfl

@[simp] theorem glmBayesClassifier_apply {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    glmBayesClassifier W φ f β x = binarySign
      (f ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ - 1 / 2) := rfl

/-- Every output of `glmBayesClassifier` lies in `{1, -1}`. -/
theorem glmBayesClassifier_mem {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    glmBayesClassifier W φ f β x = 1 ∨ glmBayesClassifier W φ f β x = -1 := binarySign_mem _

@[fun_prop] theorem measurable_glmBayesClassifier {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Measurable f) (β : EuclideanSpace ℝ (Fin k)) :
    Measurable (glmBayesClassifier W φ f β) :=
  measurable_bayesOptimalClassifier (measurable_glmCondProb W hφ hc0 hc hf β)

/-- `bayesOptimalClassifier (glmCondProb W φ f β)` equals `glmBayesClassifier W φ f β`. -/
theorem bayesOptimalClassifier_glmCondProb {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    bayesOptimalClassifier (glmCondProb W φ f β) = glmBayesClassifier W φ f β := rfl

/-- Pseudoinverse form of `glmBayesClassifier` for injective `W.mulVec`. -/
theorem glmBayesClassifier_eq_pinv {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : glmBayesClassifier W φ f β x =
      binarySign (f ⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin β⟫ - 1 / 2) := by
  rw [glmBayesClassifier_apply, inner_pinv_mul_self_mulVec hW]

private noncomputable def glmCondKernel {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Measurable f) (β : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ⟨fun x ↦ Ber((1 : ℝ), -1, Set.projIcc 0 1 zero_le_one (glmCondProb W φ f β x)),
    measurable_bernoulliKernel (continuous_subtype_val.measurable.comp
      (continuous_projIcc.measurable.comp (measurable_glmCondProb W hφ hc0 hc hf β)))⟩

private instance instIsMarkovKernelGlmCondKernel {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Measurable f) (β : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.IsMarkovKernel (glmCondKernel W hφ hc0 hc hf β) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (Ber((1 : ℝ), -1, _)); infer_instance⟩

private lemma glmJointMeasure_eq_compProd {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (β : EuclideanSpace ℝ (Fin k)) :
    glmJointMeasure W φ f β =
      (glmJointMeasure W φ f β).fst ⊗ₘ glmCondKernel W hφ hc0 hc hf β := by
  have := isProbabilityMeasure_glmJointMeasure W hφ.continuous.measurable hf β
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)
  let G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ coordMap φ (W.toEuclideanLin z)
  have hG : Measurable G := (measurable_coordMap hφ.continuous.measurable d).comp
    (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  have hfst : (glmJointMeasure W φ f β).fst = μZ.map G := by
    refine measure_eq_of_measureReal_eq fun {A} hA ↦ ?_
    rw [measureReal_def, Measure.fst_apply hA, ← measureReal_def,
      measureReal_glmJointMeasure W hφ.continuous.measurable hf hf01 β (measurable_fst hA),
      map_measureReal_apply hG hA]
    have hind : (fun z ↦ (Prod.fst ⁻¹' A).indicator (fun _ ↦ f ⟪z, β⟫) (G z, (1 : ℝ)) +
        (Prod.fst ⁻¹' A).indicator (fun _ ↦ 1 - f ⟪z, β⟫) (G z, (-1 : ℝ))) =
        (G ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; by_cases hz : G z ∈ A <;> simp [G, hz]
    rw [hind, integral_indicator (hG hA), setIntegral_const, smul_eq_mul, mul_one]
  refine measure_eq_of_measureReal_eq fun {S} hS ↦ ?_
  let g := fun z : EuclideanSpace ℝ (Fin k) ↦ S.indicator (fun _ ↦ f ⟪z, β⟫) (G z, (1 : ℝ)) +
    S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (G z, (-1 : ℝ))
  have hker : ∀ z, glmCondKernel W hφ hc0 hc hf β (G z) (Prod.mk (G z) ⁻¹' S) =
      ENNReal.ofReal (g z) := fun z ↦ by
    change Ber((1 : ℝ), -1, Set.projIcc 0 1 zero_le_one (glmCondProb W φ f β (G z))) _ = _
    rw [bernoulli_coe_apply (measurable_prodMk_left hS), show glmCondProb W φ f β (G z) = f ⟪z, β⟫
      by rw [glmCondProb_apply, leftInv_coordMap_toEuclideanLin hW hφ hc0 hc z],
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hf01 _))]
    by_cases h1 : (G z, (1 : ℝ)) ∈ S <;> by_cases h2 : (G z, (-1 : ℝ)) ∈ S <;>
      simp [g, h1, h2, ← ENNReal.ofReal_add (hf01 _).1 (sub_nonneg.mpr (hf01 _).2)]
  have hind_meas : ∀ (c : ℝ) {u : EuclideanSpace ℝ (Fin k) → ℝ}, Measurable u →
      Measurable (fun z ↦ S.indicator (fun _ ↦ u z) (G z, c)) := fun c u hu ↦ by
    have heq : (fun z ↦ S.indicator (fun _ ↦ u z) (G z, c)) =
        ((fun z ↦ (G z, c)) ⁻¹' S).indicator u := by
      ext z; by_cases hz : (G z, c) ∈ S <;> simp [hz]
    rw [heq]; exact hu.indicator ((hG.prodMk measurable_const) hS)
  have hf' : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ f ⟪z, β⟫) :=
    hf.comp (continuous_id.inner continuous_const).measurable
  have hg_meas : Measurable g := (hind_meas 1 hf').add (hind_meas (-1) (measurable_const.sub hf'))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ (hf01 _).1) _)
    (Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (hf01 _).2) _)
  rw [measureReal_glmJointMeasure W hφ.continuous.measurable hf hf01 β hS, measureReal_def,
    Measure.compProd_apply hS, hfst, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hG]
  simp_rw [hker]
  rw [← integral_toReal hg_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (integral_congr_ae (ae_of_all _ fun z ↦ ENNReal.toReal_ofReal (hg_nn z))).symm

/-- Conditional distribution of `y = 1` given `x` under `glmJointMeasure`
(`\label{coro: optimals}`). -/
theorem glm_condKernel_apply_one_ae_eq {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (β : EuclideanSpace ℝ (Fin k))
    [IsFiniteMeasure (glmJointMeasure W φ f β)] :
    (fun x ↦ (glmJointMeasure W φ f β).condKernel x {1}) =ᵐ[(glmJointMeasure W φ f β).fst]
      fun x ↦ ENNReal.ofReal (glmCondProb W φ f β x) := by
  filter_upwards [ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (glmCondKernel W hφ hc0 hc hf β)
    (glmJointMeasure_eq_compProd W hW hφ hc0 hc hf hf01 β)] with x hx
  rw [← hx]
  change Ber((1 : ℝ), -1, Set.projIcc 0 1 zero_le_one (glmCondProb W φ f β x)) {1} = _
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
    (by simp; norm_num), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  exact congrArg ENNReal.ofReal (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hf01 _)))

/-- Real-valued conditional class-one probability `P(y = 1 | x)` under `glmJointMeasure`
(`\label{coro: optimals}`). -/
theorem glm_condKernel_real_one_ae_eq {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (β : EuclideanSpace ℝ (Fin k))
    [IsFiniteMeasure (glmJointMeasure W φ f β)] :
    (fun x ↦ ((glmJointMeasure W φ f β).condKernel x).real {1}) =ᵐ[(glmJointMeasure W φ f β).fst]
      glmCondProb W φ f β := by
  filter_upwards [glm_condKernel_apply_one_ae_eq W hW hφ hc0 hc hf hf01 β] with x hx
  rw [measureReal_def, hx, ENNReal.toReal_ofReal (by rw [glmCondProb_apply]; exact (hf01 _).1)]

/-- Optimality of the GLM Bayes-optimal classifier (`\label{coro: optimals}`): under
`glmJointMeasure W φ f β`, `glmBayesClassifier W φ f β` attains the minimum standard risk
among all measurable `{±1}`-valued classifiers. -/
theorem glmBayesClassifier_standardRisk_le {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (β : EuclideanSpace ℝ (Fin k))
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    standardRisk (glmJointMeasure W φ f β) (glmBayesClassifier W φ f β) ≤
      standardRisk (glmJointMeasure W φ f β) h := by
  have := isProbabilityMeasure_glmJointMeasure W hφ.continuous.measurable hf β
  rw [← bayesOptimalClassifier_glmCondProb W φ f β]
  exact bayesOptimalClassifier_standardRisk_le_of_ae (glmJointMeasure W φ f β)
    (ae_snd_glmJointMeasure W hφ.continuous.measurable hf β)
    (glm_condKernel_real_one_ae_eq W hW hφ hc0 hc hf hf01 β).symm hm hh

end GLMBayesOptimal

end Papers.arxiv_2110_11950
