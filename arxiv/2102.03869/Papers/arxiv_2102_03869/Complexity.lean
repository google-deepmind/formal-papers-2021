module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_03869.Convergence
public import Papers.arxiv_2102_03869.Penalties
public import Papers.arxiv_2102_03869.Subdifferential

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Mini-Batch Sample Complexity, Structured Penalty Specializations, and Non-Vacuity

This module formalizes pairwise-independent and i.i.d. product-measure mini-batch variance
reduction (`minibatch_variance_le`, `minibatch_variance_pi_le`, `causal_minibatch_variance_pi_le`)
using `ProbabilityTheory.miniBatchAvg`, `ProbabilityTheory.IndepFun`, and `Measure.pi`, fixed
mini-batch iteration complexity (`inexact_proxgen_fixed_batch_complexity`,
`inexact_proxgen_fixed_batch_dist_complexity`), and total $O(1/\varepsilon^4)$ stochastic
first-order oracle complexity (`inexact_proxgen_total_oracle_complexity`) for inexact ProxGen
(Corollary 1), proving Bochner integrability alongside every expectation bound.
Structured penalty specializations and intended-domain non-vacuity witnesses live in
`Papers.«arxiv-2102.03869».ComplexityWitness`.

## Main declarations

- **Mini-batch variance reduction and complexity**: `batchStreamLaw`, `minibatch_variance_le`,
  `minibatch_variance_pi_le`, `causal_minibatch_variance_pi_le`,
  `inexact_proxgen_fixed_batch_complexity`, `inexact_proxgen_fixed_batch_dist_complexity`,
  `inexact_proxgen_total_oracle_complexity`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- `\label{cor:fixed-batch-size}` (Section 5 & Appendix B, `\eqref{eq:proof-corollary-substitute}`):
  `batchStreamLaw`, `minibatch_variance_le`, `minibatch_variance_pi_le`,
  `causal_minibatch_variance_pi_le`, `inexact_proxgen_fixed_batch_complexity`,
  `inexact_proxgen_fixed_batch_dist_complexity`, `inexact_proxgen_total_oracle_complexity`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2102_03869

/-! ### Mini-Batch Variance Reduction and Iteration Complexity -/

section MiniBatchComplexity

/-- Product probability law `(ν^⊗m)^⊗T` modeling `T` independent mini-batches of `m` i.i.d.
samples drawn from a single-sample data distribution `ν`. -/
noncomputable def batchStreamLaw {Ξ : Type*} [MeasurableSpace Ξ] (T m : ℕ)
    (ν : Measure Ξ) : Measure (Fin T → Fin m → Ξ) :=
  Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin m ↦ ν

/-- Definitional unfolding of `batchStreamLaw`. -/
lemma batchStreamLaw_def {Ξ : Type*} [MeasurableSpace Ξ] (T m : ℕ) (ν : Measure Ξ) :
    batchStreamLaw T m ν = Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin m ↦ ν := rfl

local instance instIsProbabilityMeasureBatchStreamLaw {Ξ : Type*} [MeasurableSpace Ξ]
    (T m : ℕ) (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (batchStreamLaw T m ν) := by
  rw [batchStreamLaw_def]
  infer_instance

private lemma integrable_finset_sum {α : Type*} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) prob) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) prob := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    convert h1.add h2 using 1
    ext ω; simp [Finset.sum_insert ha]

private lemma integral_finset_sum {α : Type*} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) prob) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂prob = ∑ a ∈ s, ∫ ω, f a ω ∂prob := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum : (fun ω ↦ ∑ b ∈ insert a s, f b ω) = (fun ω ↦ f a ω + ∑ b ∈ s, f b ω) := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum, integral_add h1
        (integrable_finset_sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, h2]

private lemma miniBatchAvg_sub_const_eq {N m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin N)) (meanGrad : EuclideanSpace ℝ (Fin N)) :
    miniBatchAvg v Finset.univ - meanGrad =
      (1 / (m : ℝ)) • ∑ j : Fin m, (v j - meanGrad) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  conv_lhs => rw [← miniBatchAvg_const hne meanGrad, ← miniBatchAvg_sub, miniBatchAvg_def]
  simp [one_div]

private lemma integrable_inner_centered {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {u v : Ω → EuclideanSpace ℝ (Fin N)}
    (hu : Integrable u prob) (hv : Integrable v prob)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) prob)
    (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) prob) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) prob := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) prob :=
    continuous_inner.comp_aestronglyMeasurable (hu.1.prodMk hv.1)
  refine ((hu_sq.add hv_sq).div_const 2).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪u ω, v ω⟫_ℝ| ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm (u ω) (v ω)
  have hamgm : ‖u ω‖ * ‖v ω‖ ≤ (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  exact hcs.trans hamgm

private lemma integral_inner_centered_eq_zero_of_indepFun {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsProbabilityMeasure prob]
    {X Y : Ω → EuclideanSpace ℝ (Fin N)} {meanGrad : EuclideanSpace ℝ (Fin N)}
    (hX_int : Integrable X prob) (hY_int : Integrable Y prob)
    (hX_sq : Integrable (fun ω ↦ ‖X ω - meanGrad‖ ^ 2) prob)
    (hY_sq : Integrable (fun ω ↦ ‖Y ω - meanGrad‖ ^ 2) prob)
    (hXY : IndepFun X Y prob)
    (hX_mean : ∫ ω, X ω ∂prob = meanGrad) (hY_mean : ∫ ω, Y ω ∂prob = meanGrad) :
    ∫ ω, ⟪X ω - meanGrad, Y ω - meanGrad⟫_ℝ ∂prob = 0 := by
  let proj : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin N ↦ ℝ)
  have hcoord_sq_le : ∀ (u : EuclideanSpace ℝ (Fin N)) (i : Fin N), (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
    intro u i
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ i)
  have hmul_int : ∀ i : Fin N,
      Integrable (fun ω ↦ (X ω i - meanGrad i) * (Y ω i - meanGrad i)) prob := by
    intro i
    have hXi_int : Integrable (fun ω ↦ X ω i - meanGrad i) prob :=
      ((proj i).integrable_comp hX_int).sub (integrable_const (meanGrad i))
    have hYi_int : Integrable (fun ω ↦ Y ω i - meanGrad i) prob :=
      ((proj i).integrable_comp hY_int).sub (integrable_const (meanGrad i))
    refine ((hX_sq.add hY_sq).div_const 2).mono' (hXi_int.1.mul hYi_int.1)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hx := hcoord_sq_le (X ω - meanGrad) i
    have hy := hcoord_sq_le (Y ω - meanGrad) i
    change (X ω i - meanGrad i) ^ 2 ≤ _ at hx
    change (Y ω i - meanGrad i) ^ 2 ≤ _ at hy
    have hsqx : |X ω i - meanGrad i| ^ 2 ≤ ‖X ω - meanGrad‖ ^ 2 := by rwa [sq_abs]
    have hsqy : |Y ω i - meanGrad i| ^ 2 ≤ ‖Y ω - meanGrad‖ ^ 2 := by rwa [sq_abs]
    have ham :
        |X ω i - meanGrad i| * |Y ω i - meanGrad i| ≤
          (|X ω i - meanGrad i| ^ 2 + |Y ω i - meanGrad i| ^ 2) / 2 := by
      nlinarith [sq_nonneg (|X ω i - meanGrad i| - |Y ω i - meanGrad i|)]
    have hsum :
        (|X ω i - meanGrad i| ^ 2 + |Y ω i - meanGrad i| ^ 2) / 2 ≤
          (‖X ω - meanGrad‖ ^ 2 + ‖Y ω - meanGrad‖ ^ 2) / 2 := by
      linarith
    exact ham.trans hsum
  have hinner_eq : (fun ω ↦ ⟪X ω - meanGrad, Y ω - meanGrad⟫_ℝ) =
      fun ω ↦ ∑ i : Fin N, (X ω i - meanGrad i) * (Y ω i - meanGrad i) := by
    ext ω
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner_eq, integral_finset_sum Finset.univ fun i _ ↦ hmul_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let φ_i : EuclideanSpace ℝ (Fin N) → ℝ := fun u ↦ u i - meanGrad i
  have hφ_meas : Measurable φ_i := (proj i).continuous.measurable.sub measurable_const
  have hind_i : IndepFun (φ_i ∘ X) (φ_i ∘ Y) prob := hXY.comp hφ_meas hφ_meas
  have hX_proj_int : Integrable (fun ω ↦ X ω i) prob := (proj i).integrable_comp hX_int
  have hY_proj_int : Integrable (fun ω ↦ Y ω i) prob := (proj i).integrable_comp hY_int
  have hXi_int : Integrable (φ_i ∘ X) prob := hX_proj_int.sub (integrable_const _)
  have hYi_int : Integrable (φ_i ∘ Y) prob := hY_proj_int.sub (integrable_const _)
  have hXi_zero : ∫ ω, (φ_i ∘ X) ω ∂prob = 0 := by
    change ∫ ω, (X ω i - meanGrad i) ∂prob = 0
    rw [integral_sub hX_proj_int (integrable_const _)]
    have hproj := (proj i).integral_comp_comm hX_int
    change ∫ ω, X ω i ∂prob = (∫ ω, X ω ∂prob) i at hproj
    rw [hproj, hX_mean, integral_const]
    simp
  have hYi_zero : ∫ ω, (φ_i ∘ Y) ω ∂prob = 0 := by
    change ∫ ω, (Y ω i - meanGrad i) ∂prob = 0
    rw [integral_sub hY_proj_int (integrable_const _)]
    have hproj := (proj i).integral_comp_comm hY_int
    change ∫ ω, Y ω i ∂prob = (∫ ω, Y ω ∂prob) i at hproj
    rw [hproj, hY_mean, integral_const]
    simp
  have hmul := hind_i.integral_mul_eq_mul_integral hXi_int.1 hYi_int.1
  change ∫ ω, (X ω i - meanGrad i) * (Y ω i - meanGrad i) ∂prob =
    (∫ ω, (φ_i ∘ X) ω ∂prob) * (∫ ω, (φ_i ∘ Y) ω ∂prob) at hmul
  rw [hmul, hXi_zero, hYi_zero, mul_zero]

/-- Mini-batch variance reduction: averaging `m ≥ 1` pairwise independent, unbiased stochastic
gradient samples via `ProbabilityTheory.miniBatchAvg` with single-sample variance at most `σ ^ 2`
yields an integrable squared error with expectation at most `σ ^ 2 / m`. -/
theorem minibatch_variance_le {N m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsProbabilityMeasure prob] (hm : 1 ≤ m)
    (gradSample : Fin m → Ω → EuclideanSpace ℝ (Fin N))
    (meanGrad : EuclideanSpace ℝ (Fin N)) (σ : ℝ)
    (h_int : ∀ j, Integrable (gradSample j) prob)
    (h_sq_int : ∀ j, Integrable (fun ω ↦ ‖gradSample j ω - meanGrad‖ ^ 2) prob)
    (h_indep : Pairwise fun j k ↦ IndepFun (gradSample j) (gradSample k) prob)
    (h_unbiased : ∀ j, ∫ ω, gradSample j ω ∂prob = meanGrad)
    (h_var : ∀ j, ∫ ω, ‖gradSample j ω - meanGrad‖ ^ 2 ∂prob ≤ σ ^ 2) :
    Integrable
        (fun ω ↦ ‖miniBatchAvg (fun j ↦ gradSample j ω) Finset.univ - meanGrad‖ ^ 2) prob ∧
      ∫ ω, ‖miniBatchAvg (fun j ↦ gradSample j ω) Finset.univ - meanGrad‖ ^ 2 ∂prob ≤
        σ ^ 2 / m := by
  let Z : Fin m → Ω → EuclideanSpace ℝ (Fin N) := fun j ω ↦ gradSample j ω - meanGrad
  have hZ_int : ∀ j, Integrable (Z j) prob := fun j ↦ (h_int j).sub (integrable_const meanGrad)
  have hinner_int : ∀ j k : Fin m, Integrable (fun ω ↦ ⟪Z j ω, Z k ω⟫_ℝ) prob := fun j k ↦
    integrable_inner_centered (hZ_int j) (hZ_int k) (h_sq_int j) (h_sq_int k)
  have heq : (fun ω ↦ ‖miniBatchAvg (fun j ↦ gradSample j ω) Finset.univ - meanGrad‖ ^ 2) =
      (fun ω ↦ (1 / (m : ℝ)) ^ 2 * ∑ j : Fin m, ∑ k : Fin m, ⟪Z j ω, Z k ω⟫_ℝ) := by
    ext ω
    rw [miniBatchAvg_sub_const_eq hm (fun j ↦ gradSample j ω) meanGrad, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
  have hbatch_int : Integrable
      (fun ω ↦ ‖miniBatchAvg (fun j ↦ gradSample j ω) Finset.univ - meanGrad‖ ^ 2) prob := by
    rw [heq]
    refine Integrable.const_mul ?_ ((1 / (m : ℝ)) ^ 2)
    exact integrable_finset_sum Finset.univ fun j _ ↦
      integrable_finset_sum Finset.univ fun k _ ↦ hinner_int j k
  refine ⟨hbatch_int, ?_⟩
  rw [heq, integral_const_mul]
  have hint_sum1 : ∫ ω, (∑ j : Fin m, ∑ k : Fin m, ⟪Z j ω, Z k ω⟫_ℝ) ∂prob =
      ∑ j : Fin m, ∑ k : Fin m, ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂prob := by
    rw [integral_finset_sum Finset.univ fun j _ ↦
      integrable_finset_sum Finset.univ fun k _ ↦ hinner_int j k]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_finset_sum Finset.univ fun k _ ↦ hinner_int j k
  rw [hint_sum1]
  have hdiag : ∀ j : Fin m,
      ∑ k : Fin m, ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂prob = ∫ ω, ‖Z j ω‖ ^ 2 ∂prob := by
    intro j
    rw [Finset.sum_eq_single j (fun k _ hkj ↦
      integral_inner_centered_eq_zero_of_indepFun (h_int j) (h_int k) (h_sq_int j) (h_sq_int k)
        (h_indep hkj.symm) (h_unbiased j) (h_unbiased k))
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [Z]
  have hsum_le : ∑ j : Fin m, ∑ k : Fin m, ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂prob ≤ (m : ℝ) * σ ^ 2 := by
    calc ∑ j : Fin m, ∑ k : Fin m, ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂prob
        = ∑ j : Fin m, ∫ ω, ‖Z j ω‖ ^ 2 ∂prob := Finset.sum_congr rfl fun j _ ↦ hdiag j
      _ ≤ ∑ _ : Fin m, σ ^ 2 := Finset.sum_le_sum fun j _ ↦ h_var j
      _ = (m : ℝ) * σ ^ 2 := by simp [nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (1 / (m : ℝ)) ^ 2 * ∑ j : Fin m, ∑ k : Fin m, ∫ ω, ⟪Z j ω, Z k ω⟫_ℝ ∂prob
      ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / m := by field_simp [hm_ne]

/-- Product-measure i.i.d. mini-batch variance bound: for `m ≥ 1` i.i.d. draws from `ν` under
`Measure.pi (fun _ : Fin m ↦ ν)`, averaging an unbiased single-sample gradient `gOracle` with
variance `≤ σ ^ 2` yields expected squared error `≤ σ ^ 2 / m`. -/
theorem minibatch_variance_pi_le {N m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (hm : 1 ≤ m)
    (gOracle : Ξ → EuclideanSpace ℝ (Fin N)) (meanGrad : EuclideanSpace ℝ (Fin N)) (σ : ℝ)
    (h_int : Integrable gOracle ν)
    (h_sq_int : Integrable (fun ξ ↦ ‖gOracle ξ - meanGrad‖ ^ 2) ν)
    (h_unbiased : ∫ ξ, gOracle ξ ∂ν = meanGrad)
    (h_var : ∫ ξ, ‖gOracle ξ - meanGrad‖ ^ 2 ∂ν ≤ σ ^ 2) :
    let μBatch : Measure (Fin m → Ξ) := Measure.pi (fun _ : Fin m ↦ ν)
    Integrable
        (fun batch : Fin m → Ξ ↦
          ‖miniBatchAvg (fun j ↦ gOracle (batch j)) Finset.univ - meanGrad‖ ^ 2) μBatch ∧
      ∫ batch,
        ‖miniBatchAvg (fun j ↦ gOracle (batch j)) Finset.univ - meanGrad‖ ^ 2 ∂μBatch ≤
        σ ^ 2 / m := by
  intro μBatch
  let gradSample : Fin m → (Fin m → Ξ) → EuclideanSpace ℝ (Fin N) := fun j b ↦ gOracle (b j)
  have hmp : ∀ j : Fin m, MeasurePreserving (Function.eval j) μBatch ν :=
    fun j ↦ measurePreserving_eval (fun _ : Fin m ↦ ν) j
  have hs_int : ∀ j : Fin m, Integrable (gradSample j) μBatch :=
    fun j ↦ (hmp j).integrable_comp_of_integrable h_int
  have hs_sq_int : ∀ j : Fin m,
      Integrable (fun b ↦ ‖gradSample j b - meanGrad‖ ^ 2) μBatch :=
    fun j ↦ (hmp j).integrable_comp_of_integrable h_sq_int
  have hs_unbiased : ∀ j : Fin m, ∫ b, gradSample j b ∂μBatch = meanGrad := fun j ↦ by
    have hmap := integral_map (measurable_pi_apply j).aemeasurable
      (by rw [(hmp j).map_eq]; exact h_int.1)
    rw [(hmp j).map_eq] at hmap
    exact hmap.symm.trans h_unbiased
  have hs_var : ∀ j : Fin m, ∫ b, ‖gradSample j b - meanGrad‖ ^ 2 ∂μBatch ≤ σ ^ 2 := fun j ↦ by
    have hmap := integral_map (measurable_pi_apply j).aemeasurable
      (by rw [(hmp j).map_eq]; exact h_sq_int.1)
    rw [(hmp j).map_eq] at hmap
    exact hmap.symm.le.trans h_var
  have hiindep : iIndepFun gradSample μBatch :=
    iIndepFun_pi (X := fun _ : Fin m ↦ gOracle) (fun _ ↦ h_int.1.aemeasurable)
  exact minibatch_variance_le hm gradSample meanGrad σ hs_int hs_sq_int
    (fun _ _ hjk ↦ hiindep.indepFun hjk) hs_unbiased hs_var

private lemma causal_minibatch_variance_pi_le_aux {N nT m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (hm : 1 ≤ m)
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hgf_cont : Continuous gf)
    {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
    {x_t : (Fin (nT + 1) → Fin m → Ξ) → EuclideanSpace ℝ (Fin N)} {σ : ℝ}
    (h_oracle_meas : Measurable (Function.uncurry gradOracle))
    (h_oracle_int : ∀ z, Integrable (gradOracle z) ν)
    (h_oracle_sq_int : ∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν)
    (h_unbiased : ∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z)
    (h_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2)
    (t : Fin (nT + 1)) (hx_meas : Measurable x_t)
    (hcausal : ∀ (ω : Fin (nT + 1) → Fin m → Ξ) (b : Fin m → Ξ),
      x_t (Function.update ω t b) = x_t ω) :
    let errSq : (Fin (nT + 1) → Fin m → Ξ) → ℝ := fun ω ↦
      ‖miniBatchAvg (fun j ↦ gradOracle (x_t ω) (ω t j)) Finset.univ - gf (x_t ω)‖ ^ 2
    Integrable errSq (batchStreamLaw (nT + 1) m ν) ∧
      ∫ ω, errSq ω ∂(batchStreamLaw (nT + 1) m ν) ≤ σ ^ 2 / m := by
  intro errSq
  let x_ξ : Ξ := (Measure.nonempty_of_neZero ν).some
  let b₀ : Fin m → Ξ := fun _ ↦ x_ξ
  let μBatch : Measure (Fin m → Ξ) := Measure.pi fun _ : Fin m ↦ ν
  let μOther : Measure (Fin nT → Fin m → Ξ) := Measure.pi fun _ : Fin nT ↦ μBatch
  let eSplit :
      (Fin (nT + 1) → Fin m → Ξ) ≃ᵐ (Fin m → Ξ) × (Fin nT → Fin m → Ξ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (nT + 1) ↦ Fin m → Ξ) t
  have hmp_split : MeasurePreserving eSplit (batchStreamLaw (nT + 1) m ν) (μBatch.prod μOther) := by
    rw [batchStreamLaw_def]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (nT + 1) ↦ μBatch) t
  have hsymm_t : ∀ (b : Fin m → Ξ) (ω_other : Fin nT → Fin m → Ξ),
      eSplit.symm (b, ω_other) t = b := by
    intro b ω_other
    simp [eSplit]
  have hsymm_upd : ∀ (b : Fin m → Ξ) (ω_other : Fin nT → Fin m → Ξ),
      eSplit.symm (b, ω_other) = Function.update (eSplit.symm (b₀, ω_other)) t b := by
    intro b ω_other
    ext s j
    by_cases hst : s = t
    · subst hst
      simp [eSplit]
    · simp only [Function.update_of_ne hst]
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hst
      simp [eSplit]
  let xOther : (Fin nT → Fin m → Ξ) → EuclideanSpace ℝ (Fin N) :=
    fun ω_other ↦ x_t (eSplit.symm (b₀, ω_other))
  have hx_symm : ∀ (b : Fin m → Ξ) (ω_other : Fin nT → Fin m → Ξ),
      x_t (eSplit.symm (b, ω_other)) = xOther ω_other := by
    intro b ω_other
    rw [hsymm_upd b ω_other, hcausal]
  have herr_meas : Measurable errSq := by
    have hbatch_meas : Measurable (fun ω : Fin (nT + 1) → Fin m → Ξ ↦
        miniBatchAvg (fun j : Fin m ↦ gradOracle (x_t ω) (ω t j)) Finset.univ) := by
      have hsum_meas : Measurable (fun ω : Fin (nT + 1) → Fin m → Ξ ↦
          ∑ j : Fin m, gradOracle (x_t ω) (ω t j)) := by
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact h_oracle_meas.comp
          (hx_meas.prodMk ((measurable_pi_apply j).comp (measurable_pi_apply t)))
      have hmin : (fun ω : Fin (nT + 1) → Fin m → Ξ ↦
          miniBatchAvg (fun j : Fin m ↦ gradOracle (x_t ω) (ω t j)) Finset.univ) =
          fun ω ↦ ((m : ℝ)⁻¹) • ∑ j : Fin m, gradOracle (x_t ω) (ω t j) := by
        ext ω; simp [miniBatchAvg_def]
      rw [hmin]
      exact hsum_meas.const_smul (m : ℝ)⁻¹
    exact ((hbatch_meas.sub (hgf_cont.measurable.comp hx_meas)).norm).pow_const 2
  let Φ : (Fin m → Ξ) × (Fin nT → Fin m → Ξ) → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (errSq (eSplit.symm q))
  have hΦ_meas : Measurable Φ :=
    ENNReal.measurable_ofReal.comp (herr_meas.comp eSplit.symm.measurable)
  have hΦ_eval : ∀ (b : Fin m → Ξ) (ω_other : Fin nT → Fin m → Ξ),
      Φ (b, ω_other) = ENNReal.ofReal
        (‖miniBatchAvg (fun j ↦ gradOracle (xOther ω_other) (b j)) Finset.univ -
          gf (xOther ω_other)‖ ^ 2) := by
    intro b ω_other
    dsimp [Φ, errSq]
    rw [hx_symm b ω_other, hsymm_t b ω_other]
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (errSq ω) ∂(batchStreamLaw (nT + 1) m ν) =
      ∫⁻ q, Φ q ∂(μBatch.prod μOther) := by
    have h := hmp_split.symm.lintegral_comp_emb eSplit.symm.measurableEmbedding
      (fun ω ↦ ENNReal.ofReal (errSq ω))
    exact h.symm
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (errSq ω) ∂(batchStreamLaw (nT + 1) m ν) ≤
      ENNReal.ofReal (σ ^ 2 / m) := by
    rw [hlint_eq, lintegral_prod_symm Φ hΦ_meas.aemeasurable]
    have hinner_le : ∀ ω_other : Fin nT → Fin m → Ξ,
        ∫⁻ b, Φ (b, ω_other) ∂μBatch ≤ ENNReal.ofReal (σ ^ 2 / m) := by
      intro ω_other
      let z := xOther ω_other
      obtain ⟨hb_int, hb_le⟩ := minibatch_variance_pi_le (ν := ν) hm (gradOracle z) (gf z) σ
        (h_oracle_int z) (h_oracle_sq_int z) (h_unbiased z) (h_var z)
      have hcongr : (fun b ↦ Φ (b, ω_other)) =
          fun b ↦ ENNReal.ofReal
            (‖miniBatchAvg (fun j ↦ gradOracle z (b j)) Finset.univ - gf z‖ ^ 2) := by
        ext b; exact hΦ_eval b ω_other
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hb_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hb_le
    calc ∫⁻ ω_other, ∫⁻ b, Φ (b, ω_other) ∂μBatch ∂μOther
        ≤ ∫⁻ _ : Fin nT → Fin m → Ξ, ENNReal.ofReal (σ ^ 2 / m) ∂μOther :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (σ ^ 2 / m) := by simp
  have herr_nn : 0 ≤ᵐ[batchStreamLaw (nT + 1) m ν] errSq :=
    Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  have herr_int : Integrable errSq (batchStreamLaw (nT + 1) m ν) :=
    ⟨herr_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal herr_nn).mpr (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)⟩
  refine ⟨herr_int, ?_⟩
  have hofReal : ENNReal.ofReal (∫ ω, errSq ω ∂(batchStreamLaw (nT + 1) m ν)) ≤
      ENNReal.ofReal (σ ^ 2 / m) := by
    rwa [ofReal_integral_eq_lintegral_ofReal herr_int herr_nn]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal

/-- Multi-step causal mini-batch variance bound on `batchStreamLaw T m ν`: if at step `t : Fin T`
the iterate `x_t` does not depend on step `t`'s fresh mini-batch draw `ω t`, then the mini-batch
gradient error has integrable squared norm bounded in expectation by `σ ^ 2 / m`. -/
theorem causal_minibatch_variance_pi_le {N T m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (hm : 1 ≤ m)
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hgf_cont : Continuous gf)
    {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
    {x_t : (Fin T → Fin m → Ξ) → EuclideanSpace ℝ (Fin N)} {σ : ℝ}
    (h_oracle_meas : Measurable (Function.uncurry gradOracle))
    (h_oracle_int : ∀ z, Integrable (gradOracle z) ν)
    (h_oracle_sq_int : ∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν)
    (h_unbiased : ∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z)
    (h_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2)
    (t : Fin T) (hx_meas : Measurable x_t)
    (hcausal : ∀ (ω : Fin T → Fin m → Ξ) (b : Fin m → Ξ),
      x_t (Function.update ω t b) = x_t ω) :
    let errSq : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦
      ‖miniBatchAvg (fun j ↦ gradOracle (x_t ω) (ω t j)) Finset.univ - gf (x_t ω)‖ ^ 2
    Integrable errSq (batchStreamLaw T m ν) ∧
      ∫ ω, errSq ω ∂(batchStreamLaw T m ν) ≤ σ ^ 2 / m := by
  rcases T with _ | nT
  · exact Fin.elim0 t
  · exact causal_minibatch_variance_pi_le_aux hm hgf_cont h_oracle_meas h_oracle_int
      h_oracle_sq_int h_unbiased h_var t hx_meas hcausal

private lemma rhs_stream_integral_le {N T m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hgf_cont : Continuous gf)
    {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
    {x g : (Fin T → Fin m → Ξ) → ℕ → EuclideanSpace ℝ (Fin N)}
    {C₁ C₂ C₃ Δ σ ε : ℝ}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hε : 0 < ε) (hC₁ : 0 < C₁)
    (h_oracle_meas : Measurable (Function.uncurry gradOracle))
    (h_oracle_int : ∀ z, Integrable (gradOracle z) ν)
    (h_oracle_sq_int : ∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν)
    (h_unbiased : ∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z)
    (h_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hx_meas : ∀ t : Fin T, Measurable (fun ω ↦ x ω t.1))
    (hcausal : ∀ (t : Fin T) (ω : Fin T → Fin m → Ξ) (b : Fin m → Ξ),
      x (Function.update ω t b) t.1 = x ω t.1)
    (hg_batch : ∀ (t : Fin T) ω,
      g ω t.1 = miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ)
    (hT_ge : (T : ℝ) ≥ 2 * (C₂ * Δ + C₃) / ε ^ 2)
    (hm_ge : (m : ℝ) ≥ 2 * C₁ * σ ^ 2 / ε ^ 2) :
    let rhs : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦
      (C₁ / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖g ω t - gf (x ω t)‖ ^ 2 +
        (C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ))
    Integrable rhs (batchStreamLaw T m ν) ∧
      ∫ ω, rhs ω ∂(batchStreamLaw T m ν) ≤ ε ^ 2 := by
  intro rhs
  let μ := batchStreamLaw T m ν
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hstep : ∀ t : Fin T,
      Integrable (fun ω ↦ ‖g ω t.1 - gf (x ω t.1)‖ ^ 2) μ ∧
        ∫ ω, ‖g ω t.1 - gf (x ω t.1)‖ ^ 2 ∂μ ≤ σ ^ 2 / (m : ℝ) := by
    intro t
    have heq : (fun ω ↦ ‖g ω t.1 - gf (x ω t.1)‖ ^ 2) =
        fun ω ↦ ‖miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ -
          gf (x ω t.1)‖ ^ 2 := by
      ext ω; rw [hg_batch t ω]
    rw [heq]
    exact causal_minibatch_variance_pi_le hm hgf_cont h_oracle_meas h_oracle_int
      h_oracle_sq_int h_unbiased h_var t (hx_meas t) (hcausal t)
  have hg_err_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ‖g ω t - gf (x ω t)‖ ^ 2) μ :=
    fun t ht ↦ (hstep ⟨t, Finset.mem_range.mp ht⟩).1
  have hg_var_le : ∀ t ∈ Finset.range T,
      ∫ ω, ‖g ω t - gf (x ω t)‖ ^ 2 ∂μ ≤ σ ^ 2 / (m : ℝ) :=
    fun t ht ↦ (hstep ⟨t, Finset.mem_range.mp ht⟩).2
  have hrhs_int : Integrable rhs μ :=
    ((integrable_finset_sum (Finset.range T) hg_err_int).const_mul (C₁ / (T : ℝ))).add
      (integrable_const _)
  refine ⟨hrhs_int, ?_⟩
  have hrhs_int_eq : ∫ ω, rhs ω ∂μ =
      (C₁ / (T : ℝ)) * (∑ t ∈ Finset.range T, ∫ ω, ‖g ω t - gf (x ω t)‖ ^ 2 ∂μ) +
        (C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ)) := by
    dsimp [rhs]
    rw [integral_add ((integrable_finset_sum (Finset.range T) hg_err_int).const_mul _)
        (integrable_const _), integral_const_mul,
      integral_finset_sum (Finset.range T) hg_err_int]
    simp [μ]
  have hsum_var : ∑ t ∈ Finset.range T, ∫ ω, ‖g ω t - gf (x ω t)‖ ^ 2 ∂μ ≤
      (T : ℝ) * (σ ^ 2 / (m : ℝ)) := by
    calc ∑ t ∈ Finset.range T, ∫ ω, ‖g ω t - gf (x ω t)‖ ^ 2 ∂μ
        ≤ ∑ _ ∈ Finset.range T, (σ ^ 2 / (m : ℝ)) := Finset.sum_le_sum hg_var_le
      _ = (T : ℝ) * (σ ^ 2 / (m : ℝ)) := by simp [nsmul_eq_mul]
  have hm_term : (C₁ / (T : ℝ)) * ((T : ℝ) * (σ ^ 2 / (m : ℝ))) ≤ ε ^ 2 / 2 := by
    have hmul : 2 * C₁ * σ ^ 2 ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_ge
    have h1 : C₁ * σ ^ 2 / (m : ℝ) ≤ ε ^ 2 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have heq : (C₁ / (T : ℝ)) * ((T : ℝ) * (σ ^ 2 / (m : ℝ))) = C₁ * σ ^ 2 / (m : ℝ) := by
      field_simp [hT_pos.ne']
    linarith
  have hT_term : C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ) ≤ ε ^ 2 / 2 := by
    have hmul : 2 * (C₂ * Δ + C₃) ≤ (T : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hT_ge
    have h1 : (C₂ * Δ + C₃) / (T : ℝ) ≤ ε ^ 2 / 2 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have heq : C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ) = (C₂ * Δ + C₃) / (T : ℝ) := by ring
    linarith
  rw [hrhs_int_eq]
  have h1 := mul_le_mul_of_nonneg_left hsum_var (by positivity : (0 : ℝ) ≤ C₁ / (T : ℝ))
  linarith

private lemma continuous_of_lip {N : ℕ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L : ℝ} (hL : 0 < L)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖) : Continuous gf := by
  have hlip : LipschitzWith (Real.toNNReal L) gf := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm]
    exact hf_lip u v
  exact hlip.continuous

/-- Fixed mini-batch sample complexity for inexact ProxGen on the i.i.d. mini-batch product space
`batchStreamLaw T m ν`: with `T ≥ 2 (C₂ Δ + C₃) / ε^2` iterations and mini-batch size
`m ≥ 2 C₁ σ^2 / ε^2`, the average squared Fréchet subdifferential distance is integrable and has
expectation at most `ε^2`. -/
theorem inexact_proxgen_fixed_batch_complexity {N T m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
    {x g m_est xStar : (Fin T → Fin m → Ξ) → ℕ → EuclideanSpace ℝ (Fin N)}
    {D : (Fin T → Fin m → Ξ) → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {α : ℕ → ℝ} {err : (Fin T → Fin m → Ξ) → ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K Δ σ ε : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (h_opt : ∀ ω, ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f (x ω 0) + h (x ω 0)) - (f x_opt + h x_opt) ≤ Δ)
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ ω t, ‖x ω (t + 1) - x ω t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ ω t, ‖g ω t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : ∀ ω, m_est ω 0 = (1 - ρ₀) • g ω 0)
    (hm_rec : ∀ ω t, m_est ω (t + 1) =
      (1 - ρ₀ * μ ^ (t + 1)) • g ω (t + 1) + (ρ₀ * μ ^ (t + 1)) • m_est ω t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ ω t, (D ω t).PosDef)
    (hD_lower : ∀ ω t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D ω t) v⟫_ℝ)
    (hD_upper : ∀ ω t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D ω t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ ω t, xStar ω t =
      weightedProx (D ω t) (α t) h (x ω t - α t • matMulVec (D ω t)⁻¹ (m_est ω t)))
    (hL' : 0 ≤ L') (herr_nonneg : ∀ ω t, 0 ≤ err ω (t + 1))
    (herr_sum : ∀ ω, Summable (fun t ↦ err ω (t + 1) ^ 2))
    (herr_le : ∀ ω, ∑' t, err ω (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ ω t, (x ω (t + 1) = xStar ω t ∧ err ω (t + 1) = 0) ∨
      (‖x ω (t + 1) - xStar ω t‖ ≤ err ω (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar ω t) (err ω (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (hm : 1 ≤ m)
    (h_oracle_meas : Measurable (Function.uncurry gradOracle))
    (h_oracle_int : ∀ z, Integrable (gradOracle z) ν)
    (h_oracle_sq_int : ∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν)
    (h_unbiased : ∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z)
    (h_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hx_meas : ∀ t : Fin T, Measurable (fun ω ↦ x ω t.1))
    (hcausal : ∀ (t : Fin T) (ω : Fin T → Fin m → Ξ) (b : Fin m → Ξ),
      x (Function.update ω t b) t.1 = x ω t.1)
    (hg_batch : ∀ (t : Fin T) ω,
      g ω t.1 = miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ)
    (h_subgrad_meas : ∀ r : Fin T, AEStronglyMeasurable
      (fun ω ↦ Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
      (batchStreamLaw T m ν))
    (hε : 0 < ε) (hT : 1 ≤ T)
    (hT_ge : (T : ℝ) ≥ 2 * (proxGenConstC₂ L δ γ (α 0) * Δ +
      proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K) / ε ^ 2)
    (hm_ge : (m : ℝ) ≥ 2 * proxGenConstC₁ L δ γ (α 0) * σ ^ 2 / ε ^ 2) :
    let lhs : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦ (1 / (T : ℝ)) * ∑ r : Fin T,
      Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2
    Integrable lhs (batchStreamLaw T m ν) ∧
      ∫ ω, lhs ω ∂(batchStreamLaw T m ν) ≤ ε ^ 2 := by
  intro lhs
  let C₁ := proxGenConstC₁ L δ γ (α 0)
  let C₂ := proxGenConstC₂ L δ γ (α 0)
  let C₃ := proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K
  have hC₁ : 0 < C₁ := proxGenConstC₁_pos hL hγ (hα_pos 0) hα₀
  let rhs : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦
    (C₁ / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖g ω t - gf (x ω t)‖ ^ 2 +
      (C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ))
  have hlhs_nn : ∀ ω, 0 ≤ lhs ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h_pt : ∀ ω, lhs ω ≤ rhs ω := fun ω ↦ by
    dsimp [lhs, rhs]
    rw [Fin.sum_univ_eq_sum_range (fun t ↦
      Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (t + 1))) ^ 2) T]
    linarith [inexact_proxgen_convergence_explicit hL hf_grad hf_lip hh_cont hh_bdd (h_opt ω)
      hD_bound (hx_step ω) hG (hg_bound ω) hρ₀0 hρ₀1 hμ0 hμ1 (hm₀ ω) (hm_rec ω) hδ hγ
      (hD_posDef ω) (hD_lower ω) (hD_upper ω) hα_pos hα_anti hα₀ (hxStar ω) hL'
      (herr_nonneg ω) (herr_sum ω) (herr_le ω) (h_approx ω) hT]
  obtain ⟨hrhs_int, hrhs_le⟩ := rhs_stream_integral_le (ν := ν) (continuous_of_lip hL hf_lip)
    (x := x) (g := g) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (Δ := Δ) (σ := σ) (ε := ε)
    hm hT hε hC₁ h_oracle_meas h_oracle_int h_oracle_sq_int h_unbiased h_var hx_meas hcausal
    hg_batch hT_ge hm_ge
  have hlhs_meas : AEStronglyMeasurable lhs (batchStreamLaw T m ν) := by
    have hsum : lhs = (1 / (T : ℝ)) • ∑ r : Fin T, fun ω ↦
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2 := by
      ext ω; simp [lhs, smul_eq_mul]
    rw [hsum]
    exact (Finset.aestronglyMeasurable_sum Finset.univ
      fun r _ ↦ (h_subgrad_meas r).pow 2).const_smul (1 / (T : ℝ))
  have hlhs_int : Integrable lhs (batchStreamLaw T m ν) :=
    hrhs_int.mono' hlhs_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hlhs_nn ω)]
      exact h_pt ω)
  exact ⟨hlhs_int, (integral_mono hlhs_int hrhs_int h_pt).trans hrhs_le⟩

/-- Expected unsquared subdifferential distance bound `𝔼[dist(0, ∂̂F(x_R))] ≤ ε` (together with
Bochner integrability) under the fixed mini-batch complexity regime `T ≥ 2 (C₂ Δ + C₃) / ε^2`
and `m ≥ 2 C₁ σ^2 / ε^2`. -/
theorem inexact_proxgen_fixed_batch_dist_complexity {N T m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
    {x g m_est xStar : (Fin T → Fin m → Ξ) → ℕ → EuclideanSpace ℝ (Fin N)}
    {D : (Fin T → Fin m → Ξ) → ℕ → Matrix (Fin N) (Fin N) ℝ}
    {α : ℕ → ℝ} {err : (Fin T → Fin m → Ξ) → ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K Δ σ ε : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (h_opt : ∀ ω, ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f (x ω 0) + h (x ω 0)) - (f x_opt + h x_opt) ≤ Δ)
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ ω t, ‖x ω (t + 1) - x ω t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ ω t, ‖g ω t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : ∀ ω, m_est ω 0 = (1 - ρ₀) • g ω 0)
    (hm_rec : ∀ ω t, m_est ω (t + 1) =
      (1 - ρ₀ * μ ^ (t + 1)) • g ω (t + 1) + (ρ₀ * μ ^ (t + 1)) • m_est ω t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ ω t, (D ω t).PosDef)
    (hD_lower : ∀ ω t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D ω t) v⟫_ℝ)
    (hD_upper : ∀ ω t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D ω t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ ω t, xStar ω t =
      weightedProx (D ω t) (α t) h (x ω t - α t • matMulVec (D ω t)⁻¹ (m_est ω t)))
    (hL' : 0 ≤ L') (herr_nonneg : ∀ ω t, 0 ≤ err ω (t + 1))
    (herr_sum : ∀ ω, Summable (fun t ↦ err ω (t + 1) ^ 2))
    (herr_le : ∀ ω, ∑' t, err ω (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ ω t, (x ω (t + 1) = xStar ω t ∧ err ω (t + 1) = 0) ∨
      (‖x ω (t + 1) - xStar ω t‖ ≤ err ω (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar ω t) (err ω (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (hm : 1 ≤ m)
    (h_oracle_meas : Measurable (Function.uncurry gradOracle))
    (h_oracle_int : ∀ z, Integrable (gradOracle z) ν)
    (h_oracle_sq_int : ∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν)
    (h_unbiased : ∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z)
    (h_var : ∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2)
    (hx_meas : ∀ t : Fin T, Measurable (fun ω ↦ x ω t.1))
    (hcausal : ∀ (t : Fin T) (ω : Fin T → Fin m → Ξ) (b : Fin m → Ξ),
      x (Function.update ω t b) t.1 = x ω t.1)
    (hg_batch : ∀ (t : Fin T) ω,
      g ω t.1 = miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ)
    (h_subgrad_meas : ∀ r : Fin T, AEStronglyMeasurable
      (fun ω ↦ Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
      (batchStreamLaw T m ν))
    (hε : 0 < ε) (hT : 1 ≤ T)
    (hT_ge : (T : ℝ) ≥ 2 * (proxGenConstC₂ L δ γ (α 0) * Δ +
      proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K) / ε ^ 2)
    (hm_ge : (m : ℝ) ≥ 2 * proxGenConstC₁ L δ γ (α 0) * σ ^ 2 / ε ^ 2) :
    let distAvg : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦ (1 / (T : ℝ)) * ∑ r : Fin T,
      Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1)))
    Integrable distAvg (batchStreamLaw T m ν) ∧
      ∫ ω, distAvg ω ∂(batchStreamLaw T m ν) ≤ ε := by
  intro distAvg
  let C₁ := proxGenConstC₁ L δ γ (α 0)
  let C₂ := proxGenConstC₂ L δ γ (α 0)
  let C₃ := proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K
  have hC₁ : 0 < C₁ := proxGenConstC₁_pos hL hγ (hα_pos 0) hα₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  let rhs : (Fin T → Fin m → Ξ) → ℝ := fun ω ↦
    (C₁ / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖g ω t - gf (x ω t)‖ ^ 2 +
      (C₂ * Δ / (T : ℝ) + C₃ / (T : ℝ))
  have hdist_nn : ∀ ω, 0 ≤ distAvg ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg)
  have h_pt : ∀ ω, distAvg ω ≤ (rhs ω + ε ^ 2) / (2 * ε) := fun ω ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
      (fun _ ↦ (1 : ℝ))
      (fun r ↦ Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_avg : distAvg ω ^ 2 ≤ (1 / (T : ℝ)) * ∑ r : Fin T,
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2 := by
      dsimp [distAvg]
      rw [mul_pow]
      calc (1 / (T : ℝ)) ^ 2 * (∑ r : Fin T,
              Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1)))) ^ 2
          ≤ (1 / (T : ℝ)) ^ 2 * ((T : ℝ) * ∑ r : Fin T,
              Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (1 / (T : ℝ)) * ∑ r : Fin T,
              Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2 := by
            field_simp [hT_pos.ne']
    have hconv : (1 / (T : ℝ)) * ∑ r : Fin T,
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) ^ 2 ≤ rhs ω := by
      dsimp [rhs]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (t + 1))) ^ 2) T]
      linarith [inexact_proxgen_convergence_explicit hL hf_grad hf_lip hh_cont hh_bdd (h_opt ω)
        hD_bound (hx_step ω) hG (hg_bound ω) hρ₀0 hρ₀1 hμ0 hμ1 (hm₀ ω) (hm_rec ω) hδ hγ
        (hD_posDef ω) (hD_lower ω) (hD_upper ω) hα_pos hα_anti hα₀ (hxStar ω) hL'
        (herr_nonneg ω) (herr_sum ω) (herr_le ω) (h_approx ω) hT]
    have hsq_sub : 0 ≤ (distAvg ω - ε) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hrhs_int, hrhs_le⟩ := rhs_stream_integral_le (ν := ν) (continuous_of_lip hL hf_lip)
    (x := x) (g := g) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (Δ := Δ) (σ := σ) (ε := ε)
    hm hT hε hC₁ h_oracle_meas h_oracle_int h_oracle_sq_int h_unbiased h_var hx_meas hcausal
    hg_batch hT_ge hm_ge
  have hbound_int : Integrable (fun ω ↦ (rhs ω + ε ^ 2) / (2 * ε)) (batchStreamLaw T m ν) :=
    (hrhs_int.add (integrable_const (ε ^ 2))).div_const (2 * ε)
  have hdist_meas : AEStronglyMeasurable distAvg (batchStreamLaw T m ν) := by
    have hsum : distAvg = (1 / (T : ℝ)) • ∑ r : Fin T, fun ω ↦
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))) := by
      ext ω; simp [distAvg, smul_eq_mul]
    rw [hsum]
    exact (Finset.aestronglyMeasurable_sum Finset.univ
      fun r _ ↦ h_subgrad_meas r).const_smul (1 / (T : ℝ))
  have hdist_int : Integrable distAvg (batchStreamLaw T m ν) :=
    hbound_int.mono' hdist_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hdist_nn ω)]
      exact h_pt ω)
  refine ⟨hdist_int, ?_⟩
  have hbound_eq : ∫ ω, (rhs ω + ε ^ 2) / (2 * ε) ∂(batchStreamLaw T m ν) =
      ((∫ ω, rhs ω ∂(batchStreamLaw T m ν)) + ε ^ 2) / (2 * ε) := by
    rw [integral_div, integral_add hrhs_int (integrable_const _)]
    simp [rhs]
  calc ∫ ω, distAvg ω ∂(batchStreamLaw T m ν)
      ≤ ∫ ω, (rhs ω + ε ^ 2) / (2 * ε) ∂(batchStreamLaw T m ν) :=
        integral_mono hdist_int hbound_int h_pt
    _ = ((∫ ω, rhs ω ∂(batchStreamLaw T m ν)) + ε ^ 2) / (2 * ε) := hbound_eq
    _ ≤ (ε ^ 2 + ε ^ 2) / (2 * ε) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp [hε.ne']; ring

private lemma nat_max_one_ceil_bounds {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ max 1 ⌈y / ε ^ 2⌉₊ ∧
      y / ε ^ 2 ≤ ((max 1 ⌈y / ε ^ 2⌉₊ : ℕ) : ℝ) ∧
      ((max 1 ⌈y / ε ^ 2⌉₊ : ℕ) : ℝ) ≤ (y + 2) / ε ^ 2 := by
  refine ⟨le_max_left 1 _,
    (Nat.le_ceil (y / ε ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 _)), ?_⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have h1_le : (1 : ℝ) ≤ 1 / ε ^ 2 := (one_le_div hε2_pos).mpr hε2_le
  have h1_lt2 : 1 / ε ^ 2 ≤ 2 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) hε2_pos.le
  rcases le_total ⌈y / ε ^ 2⌉₊ 1 with hle | hge
  · rw [max_eq_left hle, Nat.cast_one]
    exact (h1_le.trans h1_lt2).trans (div_le_div_of_nonneg_right (by linarith) hε2_pos.le)
  · rw [max_eq_right hge]
    have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y / ε ^ 2)).le
    have hsum : y / ε ^ 2 + 2 / ε ^ 2 = (y + 2) / ε ^ 2 := by ring
    linarith

/-- Explicit $O(1/\varepsilon^2)$ iteration count and $O(1/\varepsilon^4)$ total stochastic
gradient evaluation complexity for fixed-batch inexact ProxGen on `batchStreamLaw T m ν`. -/
theorem inexact_proxgen_total_oracle_complexity {N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L L' δ γ D_bound G ρ₀ μ K Δ σ ε : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (hΔ : 0 ≤ Δ) (hD_bound : 0 ≤ D_bound) (hG : 0 ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (α : ℕ → ℝ) (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hL' : 0 ≤ L') (hK : 0 ≤ K)
    (hε : 0 < ε) (hε_le : ε ≤ 1) :
    let C₁ := proxGenConstC₁ L δ γ (α 0)
    let C₂ := proxGenConstC₂ L δ γ (α 0)
    let C₃ := proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K
    let T := max 1 ⌈2 * (C₂ * Δ + C₃) / ε ^ 2⌉₊
    let m := max 1 ⌈2 * C₁ * σ ^ 2 / ε ^ 2⌉₊
    1 ≤ T ∧ 1 ≤ m ∧
      (T : ℝ) ≤ (2 * (C₂ * Δ + C₃) + 2) / ε ^ 2 ∧
      (m : ℝ) * (T : ℝ) ≤ ((2 * C₁ * σ ^ 2 + 2) * (2 * (C₂ * Δ + C₃) + 2)) / ε ^ 4 ∧
      ∀ {gradOracle : EuclideanSpace ℝ (Fin N) → Ξ → EuclideanSpace ℝ (Fin N)}
        {x g m_est xStar : (Fin T → Fin m → Ξ) → ℕ → EuclideanSpace ℝ (Fin N)}
        {D : (Fin T → Fin m → Ξ) → ℕ → Matrix (Fin N) (Fin N) ℝ}
        {err : (Fin T → Fin m → Ξ) → ℕ → ℝ},
        (∀ ω, ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
          (f (x ω 0) + h (x ω 0)) - (f x_opt + h x_opt) ≤ Δ) →
        (∀ ω t, ‖x ω (t + 1) - x ω t‖ ≤ D_bound) →
        (∀ ω t, ‖g ω t‖ ≤ G) →
        (∀ ω, m_est ω 0 = (1 - ρ₀) • g ω 0) →
        (∀ ω t, m_est ω (t + 1) =
          (1 - ρ₀ * μ ^ (t + 1)) • g ω (t + 1) + (ρ₀ * μ ^ (t + 1)) • m_est ω t) →
        (∀ ω t, (D ω t).PosDef) →
        (∀ ω t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D ω t) v⟫_ℝ) →
        (∀ ω t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D ω t)⁻¹) v⟫_ℝ) →
        (∀ ω t, xStar ω t =
          weightedProx (D ω t) (α t) h (x ω t - α t • matMulVec (D ω t)⁻¹ (m_est ω t))) →
        (∀ ω t, 0 ≤ err ω (t + 1)) →
        (∀ ω, Summable (fun t ↦ err ω (t + 1) ^ 2)) →
        (∀ ω, ∑' t, err ω (t + 1) ^ 2 ≤ K) →
        (∀ ω t, (x ω (t + 1) = xStar ω t ∧ err ω (t + 1) = 0) ∨
          (‖x ω (t + 1) - xStar ω t‖ ≤ err ω (t + 1) ∧
            ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
              (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
              IsOpen U ∧ Metric.closedBall (xStar ω t) (err ω (t + 1)) ⊆ U ∧
                (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
                (∀ u ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
                  ∀ v ∈ Metric.closedBall (xStar ω t) (err ω (t + 1)),
                    ‖gh u - gh v‖ ≤ L' * ‖u - v‖))) →
        Measurable (Function.uncurry gradOracle) →
        (∀ z, Integrable (gradOracle z) ν) →
        (∀ z, Integrable (fun ξ ↦ ‖gradOracle z ξ - gf z‖ ^ 2) ν) →
        (∀ z, ∫ ξ, gradOracle z ξ ∂ν = gf z) →
        (∀ z, ∫ ξ, ‖gradOracle z ξ - gf z‖ ^ 2 ∂ν ≤ σ ^ 2) →
        (∀ t : Fin T, Measurable (fun ω ↦ x ω t.1)) →
        (∀ (t : Fin T) (ω : Fin T → Fin m → Ξ) (b : Fin m → Ξ),
          x (Function.update ω t b) t.1 = x ω t.1) →
        (∀ (t : Fin T) ω,
          g ω t.1 = miniBatchAvg (fun j ↦ gradOracle (x ω t.1) (ω t j)) Finset.univ) →
        (∀ r : Fin T, AEStronglyMeasurable
          (fun ω ↦ Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
          (batchStreamLaw T m ν)) →
        Integrable (fun ω ↦ (1 / (T : ℝ)) * ∑ r : Fin T,
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
          (batchStreamLaw T m ν) ∧
        ∫ ω, ((1 / (T : ℝ)) * ∑ r : Fin T,
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x ω (r.1 + 1))))
          ∂(batchStreamLaw T m ν) ≤ ε := by
  intro C₁ C₂ C₃ T m
  have hC₁ : 0 < C₁ := proxGenConstC₁_pos hL hγ (hα_pos 0) hα₀
  have hC₂ : 0 < C₂ := proxGenConstC₂_pos hL hγ (hα_pos 0) hα₀
  have hC₃ : 0 < C₃ := proxGenConstC₃_pos hL hL' hγ (hα_pos 0) hα₀ hD_bound hG hρ₀0 hμ0 hμ1 hK
  obtain ⟨hT1, hT_ge, hT_le⟩ := nat_max_one_ceil_bounds
    (y := 2 * (C₂ * Δ + C₃)) (by positivity) hε hε_le
  obtain ⟨hm1, hm_ge, hm_le⟩ := nat_max_one_ceil_bounds
    (y := 2 * C₁ * σ ^ 2) (by positivity) hε hε_le
  refine ⟨hT1, hm1, hT_le, ?_, fun h_opt hx_step hg_bound hm₀ hm_rec hD_posDef hD_lower
    hD_upper hxStar herr_nonneg herr_sum herr_le h_approx h_omeas h_oint h_osq h_unbiased h_var
    hx_meas hcausal hg_batch h_subgrad_meas ↦
    inexact_proxgen_fixed_batch_dist_complexity hL hf_grad hf_lip hh_cont hh_bdd
      h_opt hD_bound hx_step hG hg_bound hρ₀0 hρ₀1 hμ0 hμ1 hm₀ hm_rec hδ hγ hD_posDef
      hD_lower hD_upper hα_pos hα_anti hα₀ hxStar hL' herr_nonneg herr_sum herr_le
      h_approx hm1 h_omeas h_oint h_osq h_unbiased h_var hx_meas hcausal hg_batch
      h_subgrad_meas hε hT1 hT_ge hm_ge⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc (m : ℝ) * (T : ℝ)
      ≤ ((2 * C₁ * σ ^ 2 + 2) / ε ^ 2) * ((2 * (C₂ * Δ + C₃) + 2) / ε ^ 2) :=
        mul_le_mul hm_le hT_le (Nat.cast_nonneg T) (by positivity)
    _ = ((2 * C₁ * σ ^ 2 + 2) * (2 * (C₂ * Δ + C₃) + 2)) / ε ^ 4 := by
        rw [div_mul_div_comm]; ring

end MiniBatchComplexity

end Papers.arxiv_2102_03869
