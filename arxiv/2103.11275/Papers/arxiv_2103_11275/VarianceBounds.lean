module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2103_11275.Defs

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample Variance Bounds for Relative Predictive Coding

Pointwise quadratic range estimates, exact fixed-critic empirical variance, and finite-sample
supremum variance bounds via coordinatewise bounded differences for *Self-supervised Representation
Learning with Relative Predictive Coding* (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.posQuadTerm`, `Papers.arxiv_2103_11275.negQuadTerm`,
  `Papers.arxiv_2103_11275.posVarianceBound`, `Papers.arxiv_2103_11275.negVarianceBound`:
  pointwise positive and negative quadratic score terms and explicit variance upper-bound constants.
- `Papers.arxiv_2103_11275.posQuadTerm_mem_Icc`,
  `Papers.arxiv_2103_11275.negQuadTerm_mem_Icc`,
  `Papers.arxiv_2103_11275.variance_posQuadTerm_le`,
  `Papers.arxiv_2103_11275.variance_negQuadTerm_le`:
  sharp range and single-observation variance bounds on `[-α / γ, 1 / β]`.
- `Papers.arxiv_2103_11275.variance_rpcEmpiricalScore_eq`,
  `Papers.arxiv_2103_11275.variance_rpcEmpiricalScore_le`:
  exact variance decomposition and explicit upper bound for the empirical score of a fixed critic.
- `Papers.arxiv_2103_11275.variance_jRPCEmpirical_le`,
  `Papers.arxiv_2103_11275.exists_variance_jRPCEmpirical_constants`:
  finite-sample variance bound for the supremum empirical estimator `jRPCEmpirical`.

## Source correspondence

- `sections/2_method.tex` (``) and
  `sections/proofs/proof_prop2.tex` (``, ``) in
  `arXiv:2103.11275v3`.

## Formalization Notes

In `sections/proofs/proof_prop2.tex`, the unnumbered rearrangement preceding ``
writes `+ (1 / m) ∑_{j=m}^n` in place of `- (1 / m) ∑_{j=1}^m`; the theorem statement
`` itself holds verbatim for the supremum estimator via the
Efron-Stein-Popoviciu bounded-differences variance inequality.
-/

public section

namespace Papers.arxiv_2103_11275

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise Quadratic Score Range and Single-Sample Variance Bounds -/

section QuadraticBounds

/-- Pointwise positive-sample quadratic score `u - (β / 2) * u ^ 2` appearing in the RPC
objective. -/
noncomputable def posQuadTerm (β u : ℝ) : ℝ :=
  u - (β / 2) * u ^ 2

lemma posQuadTerm_def (β u : ℝ) : posQuadTerm β u = u - (β / 2) * u ^ 2 := by rfl

/-- Pointwise negative-sample quadratic score `α * u + (γ / 2) * u ^ 2` subtracted in the RPC
objective. -/
noncomputable def negQuadTerm (α γ u : ℝ) : ℝ :=
  α * u + (γ / 2) * u ^ 2

lemma negQuadTerm_def (α γ u : ℝ) : negQuadTerm α γ u = α * u + (γ / 2) * u ^ 2 := by rfl

/-- Explicit upper bound `max (((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) ^ 2) ((1 / (2 * β)) ^ 2)`
for the single-sample variance of `posQuadTerm β (f z)` when `f` takes values in
`[-α / γ, 1 / β]`. -/
noncomputable def posVarianceBound (α β γ : ℝ) : ℝ :=
  max (((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) ^ 2) ((1 / (2 * β)) ^ 2)

lemma posVarianceBound_def (α β γ : ℝ) :
    posVarianceBound α β γ =
      max (((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) ^ 2) ((1 / (2 * β)) ^ 2) := by rfl

/-- Explicit upper bound `max ((α ^ 2 / (2 * γ)) ^ 2) (((2 * α * β + γ) / (2 * β ^ 2)) ^ 2)`
for the single-sample variance of `negQuadTerm α γ (f z)` when `f` takes values in
`[-α / γ, 1 / β]`. -/
noncomputable def negVarianceBound (α β γ : ℝ) : ℝ :=
  max ((α ^ 2 / (2 * γ)) ^ 2) (((2 * α * β + γ) / (2 * β ^ 2)) ^ 2)

lemma negVarianceBound_def (α β γ : ℝ) :
    negVarianceBound α β γ =
      max ((α ^ 2 / (2 * γ)) ^ 2) (((2 * α * β + γ) / (2 * β ^ 2)) ^ 2) := by rfl

/-- Strict positivity of `posVarianceBound α β γ` for `0 < β`. -/
theorem posVarianceBound_pos (α : ℝ) {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    0 < posVarianceBound α β γ := by
  rw [posVarianceBound_def]
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Strict positivity of `negVarianceBound α β γ` for `0 ≤ α`, `0 < β`, and `0 < γ`. -/
theorem negVarianceBound_pos {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < negVarianceBound α β γ := by
  rw [negVarianceBound_def]
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- For `0 ≤ α`, `0 < β`, `0 < γ`, and `u ∈ [-α / γ, 1 / β]`, the positive-sample quadratic term
`posQuadTerm β u` lies in `[-(2 * α * γ + β * α ^ 2) / (2 * γ ^ 2), 1 / (2 * β)]`. -/
theorem posQuadTerm_mem_Icc {α β γ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    -(2 * α * γ + β * α ^ 2) / (2 * γ ^ 2) ≤ posQuadTerm β u ∧
      posQuadTerm β u ≤ 1 / (2 * β) := by
  rcases hu with ⟨huL, huU⟩
  rw [neg_div] at huL
  rw [posQuadTerm_def]
  have hL_diff : 0 ≤ (u + α / γ) * (1 - (β / 2) * (u - α / γ)) := by
    have h1 : 0 ≤ u + α / γ := by linarith
    have h2 : β * (u - α / γ) ≤ 1 := by
      have hsub : u - α / γ ≤ 1 / β := by
        have hαγ : 0 ≤ α / γ := div_nonneg hα hγ.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hβ.le
      rwa [mul_one_div_cancel hβ.ne'] at hmul
    exact mul_nonneg h1 (by linarith)
  have hL_ident :
      (u - (β / 2) * u ^ 2) - (-(2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) =
        (u + α / γ) * (1 - (β / 2) * (u - α / γ)) := by
    field_simp [hγ.ne']
    ring
  have hU_ident :
      1 / (2 * β) - (u - (β / 2) * u ^ 2) = (β / 2) * (u - 1 / β) ^ 2 := by
    field_simp [hβ.ne']
    ring
  have hU_nonneg : 0 ≤ (β / 2) * (u - 1 / β) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ α`, `0 < β`, `0 < γ`, and `u ∈ [-α / γ, 1 / β]`, the negative-sample quadratic term
`negQuadTerm α γ u` lies in `[-(α ^ 2) / (2 * γ), (2 * α * β + γ) / (2 * β ^ 2)]`. -/
theorem negQuadTerm_mem_Icc {α β γ u : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (hu : u ∈ Set.Icc (-α / γ) (1 / β)) :
    -(α ^ 2) / (2 * γ) ≤ negQuadTerm α γ u ∧
      negQuadTerm α γ u ≤ (2 * α * β + γ) / (2 * β ^ 2) := by
  rcases hu with ⟨huL, huU⟩
  rw [negQuadTerm_def]
  have hL_ident :
      (α * u + (γ / 2) * u ^ 2) - (-(α ^ 2) / (2 * γ)) = (γ / 2) * (u + α / γ) ^ 2 := by
    field_simp [hγ.ne']
    ring
  have hL_nonneg : 0 ≤ (γ / 2) * (u + α / γ) ^ 2 := by positivity
  have hU_diff : 0 ≤ (1 / β - u) * (α + (γ / 2) * (1 / β + u)) := by
    have h1 : 0 ≤ 1 / β - u := by linarith
    have h2 : 0 ≤ α + (γ / 2) * (1 / β + u) := by
      have h3 : α + (γ / 2) * (1 / β + (-α / γ)) ≤ α + (γ / 2) * (1 / β + u) := by
        nlinarith [hγ.le]
      have h4 : α + (γ / 2) * (1 / β + (-α / γ)) = α / 2 + γ / (2 * β) := by
        field_simp [hβ.ne', hγ.ne']
        ring
      have h5 : 0 ≤ α / 2 + γ / (2 * β) := by positivity
      linarith
    exact mul_nonneg h1 h2
  have hU_ident :
      (2 * α * β + γ) / (2 * β ^ 2) - (α * u + (γ / 2) * u ^ 2) =
        (1 / β - u) * (α + (γ / 2) * (1 / β + u)) := by
    field_simp [hβ.ne']
    ring
  exact ⟨by linarith, by linarith⟩

private lemma sq_le_max_sq_of_mem_Icc {a b y : ℝ} (ha : 0 ≤ a) (hyL : -a ≤ y) (hyU : y ≤ b) :
    y ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_total 0 y with hy0 | hy0
  · exact (sq_le_sq₀ hy0 (hy0.trans hyU)).mpr hyU |>.trans (le_max_right _ _)
  · have hneg : -y ≤ a := by linarith
    have hsq : (-y) ^ 2 ≤ a ^ 2 := (sq_le_sq₀ (by linarith) ha).mpr hneg
    simpa only [neg_sq] using hsq.trans (le_max_left _ _)

private lemma variance_le_max_sq_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 ≤ a) {g : Ω → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ z, -a ≤ g z ∧ g z ≤ b) :
    variance g μ ≤ max (a ^ 2) (b ^ 2) := by
  have hpt : ∀ z, g z ^ 2 ≤ max (a ^ 2) (b ^ 2) := fun z ↦
    sq_le_max_sq_of_mem_Icc ha (hg_bdd z).1 (hg_bdd z).2
  have hint : Integrable (fun z ↦ g z ^ 2) μ := by
    refine (integrable_const (max (a ^ 2) (b ^ 2))).mono'
      (hg_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt z
  calc
    variance g μ ≤ ∫ z, g z ^ 2 ∂μ := variance_le_expectation_sq hg_meas.aestronglyMeasurable
    _ ≤ ∫ _ : Ω, max (a ^ 2) (b ^ 2) ∂μ := integral_mono hint (integrable_const _) hpt
    _ = max (a ^ 2) (b ^ 2) := by simp

/-- Single-observation variance bound for `posQuadTerm β (f z)` under any probability measure `μ`
when `f` is measurable and valued in `[-α / γ, 1 / β]`. -/
theorem variance_posQuadTerm_le {Ω : Type*} [MeasurableSpace Ω] {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    variance (fun z ↦ posQuadTerm β (f z)) μ ≤ posVarianceBound α β γ := by
  rw [posVarianceBound_def]
  have hm : Measurable (fun z ↦ posQuadTerm β (f z)) := by
    simp only [posQuadTerm_def]
    fun_prop
  refine variance_le_max_sq_of_mem_Icc μ (by positivity) hm fun z ↦ ?_
  have hb := posQuadTerm_mem_Icc hα hβ hγ (hf_bdd z)
  exact ⟨by simpa only [neg_div] using hb.1, hb.2⟩

/-- Single-observation variance bound for `negQuadTerm α γ (f z)` under any probability measure `μ`
when `f` is measurable and valued in `[-α / γ, 1 / β]`. -/
theorem variance_negQuadTerm_le {Ω : Type*} [MeasurableSpace Ω] {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    variance (fun z ↦ negQuadTerm α γ (f z)) μ ≤ negVarianceBound α β γ := by
  rw [negVarianceBound_def]
  have hm : Measurable (fun z ↦ negQuadTerm α γ (f z)) := by
    simp only [negQuadTerm_def]
    fun_prop
  refine variance_le_max_sq_of_mem_Icc μ (by positivity) hm fun z ↦ ?_
  have hb := negQuadTerm_mem_Icc hα hβ hγ (hf_bdd z)
  exact ⟨by simpa only [neg_div] using hb.1, hb.2⟩

end QuadraticBounds

/-! ### 2. Fixed-Critic and Supremum Finite-Sample Variance Bounds -/

section EmpiricalRearrangement

/-- Decomposition of `rpcEmpiricalScore` into sample averages of `posQuadTerm` over positive pairs
and `negQuadTerm` over negative pairs. -/
theorem rpcEmpiricalScore_eq_quadTerms {𝒳 𝒴 : Type*} (α β γ : ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) (f : 𝒳 × 𝒴 → ℝ) :
    rpcEmpiricalScore α β γ posSamples negSamples f =
      (n : ℝ)⁻¹ * (∑ i : Fin n, posQuadTerm β (f (posSamples i))) -
        (m : ℝ)⁻¹ * (∑ j : Fin m, negQuadTerm α γ (f (negSamples j))) := by
  rw [rpcEmpiricalScore_def]
  simp only [posQuadTerm_def, negQuadTerm_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end EmpiricalRearrangement

section FiniteSampleVariance

variable {𝒳 𝒴 Θ_type : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma rpcPopulationScore_eq_quadTerms (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    [IsFiniteMeasure P_XY] {f : 𝒳 × 𝒴 → ℝ} (hf : f ∈ admissibleCritics P_XY) :
    rpcPopulationScore α β γ P_XY f =
      (∫ z, posQuadTerm β (f z) ∂P_XY) -
        (∫ z, negQuadTerm α γ (f z) ∂marginalProd P_XY) := by
  rw [mem_admissibleCritics_iff] at hf
  rcases hf with ⟨hfP, hfQ⟩
  have hfP1 : Integrable f P_XY := hfP.integrable one_le_two
  have hfP2 : Integrable (fun z ↦ (β / 2) * f z ^ 2) P_XY := hfP.integrable_sq.const_mul (β / 2)
  have hfQ1 : Integrable (fun z ↦ α * f z) (marginalProd P_XY) :=
    (hfQ.integrable one_le_two).const_mul α
  have hfQ2 : Integrable (fun z ↦ (γ / 2) * f z ^ 2) (marginalProd P_XY) :=
    hfQ.integrable_sq.const_mul (γ / 2)
  rw [rpcPopulationScore_def]
  simp only [posQuadTerm_def, negQuadTerm_def]
  rw [integral_sub hfP1 hfP2, integral_add hfQ1 hfQ2, integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

private lemma memLp_of_forall_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {a b : ℝ} {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ z, g z ∈ Set.Icc a b) (p : ℝ≥0∞) :
    MemLp g p μ :=
  memLp_of_bounded (ae_of_all μ hg_bdd) hg_meas.aestronglyMeasurable p

private lemma integrable_eval_pi {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Integrable h μ) (i : Fin k) :
    Integrable (fun w : Fin k → Ω ↦ h (w i)) (Measure.pi fun _ : Fin k ↦ μ) :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hh).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin k ↦ μ) i))

private lemma integral_empirical_avg {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 0 < k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Integrable h μ) :
    (∫ w : Fin k → Ω, (k : ℝ)⁻¹ * ∑ i : Fin k, h (w i) ∂Measure.pi (fun _ : Fin k ↦ μ)) =
      ∫ z, h z ∂μ := by
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi μ hh i]
  have hcoord : ∀ i : Fin k,
      (∫ w : Fin k → Ω, h (w i) ∂Measure.pi (fun _ : Fin k ↦ μ)) = ∫ z, h z ∂μ := fun i ↦ by
    have hmp : Measure.map (fun w : Fin k → Ω ↦ w i) (Measure.pi fun _ : Fin k ↦ μ) = μ :=
      (measurePreserving_eval (fun _ : Fin k ↦ μ) i).map_eq
    nth_rw 2 [← hmp]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (hmp.symm ▸ hh.aestronglyMeasurable)).symm
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

/-- Unbiasedness of the fixed-critic empirical score: for `0 < n` and `0 < m`, the expectation of
`rpcEmpiricalScore α β γ s.1 s.2 f` under `rpcSampleMeasure n m P_XY` equals
`rpcPopulationScore α β γ P_XY f`. -/
theorem integral_rpcEmpiricalScore (α β γ : ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] {f : 𝒳 × 𝒴 → ℝ}
    (hf : f ∈ admissibleCritics P_XY) :
    (∫ s, rpcEmpiricalScore α β γ s.1 s.2 f ∂rpcSampleMeasure n m P_XY) =
      rpcPopulationScore α β γ P_XY f := by
  have hf_orig := hf
  rw [mem_admissibleCritics_iff] at hf
  rcases hf with ⟨hfP, hfQ⟩
  have hpos_int : Integrable (fun z ↦ posQuadTerm β (f z)) P_XY := by
    simp only [posQuadTerm_def]
    exact (hfP.integrable one_le_two).sub (hfP.integrable_sq.const_mul (β / 2))
  have hneg_int : Integrable (fun z ↦ negQuadTerm α γ (f z)) (marginalProd P_XY) := by
    simp only [negQuadTerm_def]
    exact ((hfQ.integrable one_le_two).const_mul α).add (hfQ.integrable_sq.const_mul (γ / 2))
  set μP := Measure.pi (fun _ : Fin n ↦ P_XY)
  set μQ := Measure.pi (fun _ : Fin m ↦ marginalProd P_XY)
  set A : (Fin n → 𝒳 × 𝒴) → ℝ := fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (f (w i))
  set B : (Fin m → 𝒳 × 𝒴) → ℝ := fun w ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (f (w j))
  have hA_int : Integrable A μP :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_eval_pi P_XY hpos_int i).const_mul _
  have hB_int : Integrable B μQ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_eval_pi (marginalProd P_XY) hneg_int j).const_mul _
  have hfun : (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ rpcEmpiricalScore α β γ s.1 s.2 f) =
      fun s ↦ A s.1 - B s.2 := by
    ext s
    exact rpcEmpiricalScore_eq_quadTerms α β γ s.1 s.2 f
  have hfst : (∫ s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴), A s.1 ∂μP.prod μQ) = ∫ w, A w ∂μP := by
    have hmp := (measurePreserving_fst (μ := μP) (ν := μQ)).map_eq
    have hmap := integral_map measurable_fst.aemeasurable (hmp.symm ▸ hA_int.aestronglyMeasurable)
    simpa only [hmp] using hmap.symm
  have hsnd : (∫ s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴), B s.2 ∂μP.prod μQ) = ∫ w, B w ∂μQ := by
    have hmp := (measurePreserving_snd (μ := μP) (ν := μQ)).map_eq
    have hmap := integral_map measurable_snd.aemeasurable (hmp.symm ▸ hB_int.aestronglyMeasurable)
    simpa only [hmp] using hmap.symm
  rw [hfun, rpcSampleMeasure_def, integral_sub (hA_int.comp_fst μQ) (hB_int.comp_snd μP),
    hfst, hsnd, integral_empirical_avg hn P_XY hpos_int,
    integral_empirical_avg hm (marginalProd P_XY) hneg_int,
    rpcPopulationScore_eq_quadTerms α β γ P_XY hf_orig]

private lemma variance_empirical_avg {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 0 < k)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    variance (fun w : Fin k → Ω ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, h (w i))
        (Measure.pi fun _ : Fin k ↦ μ) =
      (1 / (k : ℝ)) * variance h μ := by
  rw [variance_const_mul]
  have hsum : (fun w : Fin k → Ω ↦ ∑ i : Fin k, h (w i)) =
      ∑ i : Fin k, fun w : Fin k → Ω ↦ h (w i) := by
    ext w
    simp
  rw [hsum, variance_sum_pi (fun _ ↦ hh)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

/-- Exact variance identity for the empirical RPC score of a fixed bounded measurable critic `f`:
`Var[rpcEmpiricalScore] = (1 / n) * Var_{P_XY}[posQuadTerm β ∘ f] +
  (1 / m) * Var_{P_X ⊗ P_Y}[negQuadTerm α γ ∘ f]`. -/
theorem variance_rpcEmpiricalScore_eq {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ rpcEmpiricalScore α β γ s.1 s.2 f)
        (rpcSampleMeasure n m P_XY) =
      (1 / (n : ℝ)) * variance (fun z ↦ posQuadTerm β (f z)) P_XY +
        (1 / (m : ℝ)) * variance (fun z ↦ negQuadTerm α γ (f z)) (marginalProd P_XY) := by
  have hpos_meas : Measurable (fun z ↦ posQuadTerm β (f z)) := by
    simp only [posQuadTerm_def]; fun_prop
  have hneg_meas : Measurable (fun z ↦ negQuadTerm α γ (f z)) := by
    simp only [negQuadTerm_def]; fun_prop
  have hpos_lp : MemLp (fun z ↦ posQuadTerm β (f z)) 2 P_XY :=
    memLp_of_forall_mem_Icc P_XY hpos_meas (fun z ↦ posQuadTerm_mem_Icc hα hβ hγ (hf_bdd z)) 2
  have hneg_lp : MemLp (fun z ↦ negQuadTerm α γ (f z)) 2 (marginalProd P_XY) :=
    memLp_of_forall_mem_Icc (marginalProd P_XY) hneg_meas
      (fun z ↦ negQuadTerm_mem_Icc hα hβ hγ (hf_bdd z)) 2
  set μP := Measure.pi (fun _ : Fin n ↦ P_XY)
  set μQ := Measure.pi (fun _ : Fin m ↦ marginalProd P_XY)
  set X : (Fin n → 𝒳 × 𝒴) → ℝ := fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, posQuadTerm β (f (w i))
  set Y : (Fin m → 𝒳 × 𝒴) → ℝ := fun w ↦ -((m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (f (w j)))
  have hX_lp : MemLp X 2 μP :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      hpos_lp.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _
  have hY_lp : MemLp Y 2 μQ :=
    ((memLp_finsetSum Finset.univ fun j _ ↦
      hneg_lp.comp_measurePreserving (measurePreserving_eval _ j)).const_mul _).neg
  have hfun : (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ rpcEmpiricalScore α β γ s.1 s.2 f) =
      fun s ↦ X s.1 + Y s.2 := by
    ext s
    rw [rpcEmpiricalScore_eq_quadTerms]
    simp [X, Y, sub_eq_add_neg]
  rw [hfun, rpcSampleMeasure_def, variance_add_prod hX_lp hY_lp]
  have hY_var : variance Y μQ =
      variance (fun w : Fin m → 𝒳 × 𝒴 ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, negQuadTerm α γ (f (w j)))
        μQ := variance_fun_neg
  rw [hY_var, variance_empirical_avg hn P_XY hpos_lp,
    variance_empirical_avg hm (marginalProd P_XY) hneg_lp]

/-- Finite-sample variance upper bound for the empirical RPC score of a fixed critic `f` taking
values in `[-α / γ, 1 / β]`. -/
theorem variance_rpcEmpiricalScore_le {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ z, f z ∈ Set.Icc (-α / γ) (1 / β)) :
    variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ rpcEmpiricalScore α β γ s.1 s.2 f)
        (rpcSampleMeasure n m P_XY) ≤
      (1 / (n : ℝ)) * posVarianceBound α β γ + (1 / (m : ℝ)) * negVarianceBound α β γ := by
  rw [variance_rpcEmpiricalScore_eq hα hβ hγ hn hm P_XY hf_meas hf_bdd]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (variance_posQuadTerm_le hα hβ hγ P_XY hf_meas hf_bdd)
      (by positivity))
    (mul_le_mul_of_nonneg_left
      (variance_negQuadTerm_le hα hβ hγ (marginalProd P_XY) hf_meas hf_bdd) (by positivity))

private lemma avg_le_of_forall_le {Ω : Type*} {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (w : Fin k → Ω) {q : Ω → ℝ} (hq : ∀ i, q (w i) ≤ B) :
    (k : ℝ)⁻¹ * (∑ i : Fin k, q (w i)) ≤ B := by
  by_cases hk : k = 0
  · subst hk
    simpa using hB
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    calc
      (k : ℝ)⁻¹ * ∑ i : Fin k, q (w i) ≤ (k : ℝ)⁻¹ * ∑ _ : Fin k, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hq i) (by positivity)
      _ = B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne']

private lemma bddAbove_rpcEmpiricalScore_image {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β)) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    BddAbove ((fun θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)) '' Θ) := by
  rw [isBoundedCriticFamily_iff] at hBounded
  refine ⟨1 / (2 * β) + α ^ 2 / (2 * γ), ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  dsimp only
  rw [rpcEmpiricalScore_eq_quadTerms]
  have hpos_le : (n : ℝ)⁻¹ * (∑ i : Fin n, posQuadTerm β (F θ (posSamples i))) ≤ 1 / (2 * β) :=
    avg_le_of_forall_le (B := 1 / (2 * β)) (by positivity) posSamples
      (q := fun z ↦ posQuadTerm β (F θ z)) fun i ↦
        (posQuadTerm_mem_Icc hα hβ hγ ((hBounded θ hθ).2 (posSamples i))).2
  have hneg_le :
      (m : ℝ)⁻¹ * (∑ j : Fin m, -negQuadTerm α γ (F θ (negSamples j))) ≤ α ^ 2 / (2 * γ) :=
    avg_le_of_forall_le (B := α ^ 2 / (2 * γ)) (by positivity) negSamples
      (q := fun z ↦ -negQuadTerm α γ (F θ z)) fun j ↦ by
        have hL := (negQuadTerm_mem_Icc hα hβ hγ ((hBounded θ hθ).2 (negSamples j))).1
        linarith [show -(α ^ 2) / (2 * γ) = -(α ^ 2 / (2 * γ)) by ring]
  rw [Finset.sum_neg_distrib, mul_neg] at hneg_le
  linarith

private lemma measurable_jRPCEmpirical [TopologicalSpace Θ_type] [SecondCountableTopology Θ_type]
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) {Θ : Set Θ_type}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hCont : ∀ z : 𝒳 × 𝒴, ContinuousOn (fun θ ↦ F θ z) Θ) (n m : ℕ) :
    Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
      jRPCEmpirical α β γ Θ F s.1 s.2) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · simp only [jRPCEmpirical_empty]
    exact measurable_const
  · have : SecondCountableTopology Θ := Topology.IsInducing.subtypeVal.secondCountableTopology
    obtain ⟨J, hJ_count, hJ_dense⟩ := TopologicalSpace.exists_countable_dense Θ
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre :
        (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦ jRPCEmpirical α β γ Θ F s.1 s.2) ⁻¹'
          Set.Ioi c =
        ⋃ j ∈ J, {s | c < rpcEmpiricalScore α β γ s.1 s.2 (F j.1)} := by
      ext s
      rw [Set.mem_preimage, Set.mem_Ioi, jRPCEmpirical_def,
        lt_csSup_iff (bddAbove_rpcEmpiricalScore_image hα hβ hγ hBounded s.1 s.2)
          (hΘ_ne.image _),
        Set.mem_iUnion₂]
      constructor
      · rintro ⟨_, ⟨θ, hθ, rfl⟩, hcθ⟩
        have hsub : ∀ z : 𝒳 × 𝒴, Continuous (fun q : Θ ↦ F q.1 z) := fun z ↦
          (hCont z).comp_continuous continuous_subtype_val fun q ↦ q.2
        have hcont_score : Continuous (fun q : Θ ↦ rpcEmpiricalScore α β γ s.1 s.2 (F q.1)) := by
          simp only [rpcEmpiricalScore_eq_quadTerms, posQuadTerm_def, negQuadTerm_def]
          refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)).sub
            (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_))
          · exact (hsub (s.1 i)).sub (continuous_const.mul ((hsub (s.1 i)).pow 2))
          · exact (continuous_const.mul (hsub (s.2 j))).add
              (continuous_const.mul ((hsub (s.2 j)).pow 2))
        have hopen : IsOpen {q : Θ | c < rpcEmpiricalScore α β γ s.1 s.2 (F q.1)} :=
          isOpen_lt continuous_const hcont_score
        obtain ⟨j, hj_open, hjJ⟩ :=
          hJ_dense.inter_open_nonempty _ hopen ⟨⟨θ, hθ⟩, hcθ⟩
        exact ⟨j, hjJ, hj_open⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨_, ⟨j.1, j.2, rfl⟩, hj⟩
    rw [hpre]
    refine MeasurableSet.biUnion hJ_count fun j _ ↦ ?_
    have hF_meas : Measurable (F j.1) := ((isBoundedCriticFamily_iff.mp hBounded) j.1 j.2).1
    have hscore_meas : Measurable (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        rpcEmpiricalScore α β γ s.1 s.2 (F j.1)) := by
      simp only [rpcEmpiricalScore_def]
      fun_prop
    exact measurableSet_lt measurable_const hscore_meas

private lemma abs_csSup_image_sub_le {Θ : Set Θ_type} {g₁ g₂ : Θ_type → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb₁ : BddAbove (g₁ '' Θ)) (hb₂ : BddAbove (g₂ '' Θ))
    (hdiff : ∀ θ ∈ Θ, |g₁ θ - g₂ θ| ≤ C) :
    |sSup (g₁ '' Θ) - sSup (g₂ '' Θ)| ≤ C := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · simp [hC]
  · rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have hle : sSup (g₁ '' Θ) ≤ sSup (g₂ '' Θ) + C := by
        refine csSup_le (hne.image g₁) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        linarith [(abs_sub_le_iff.mp (hdiff θ hθ)).1, le_csSup hb₂ ⟨θ, hθ, rfl⟩]
      linarith
    · have hle : sSup (g₂ '' Θ) ≤ sSup (g₁ '' Θ) + C := by
        refine csSup_le (hne.image g₂) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        linarith [(abs_sub_le_iff.mp (hdiff θ hθ)).2, le_csSup hb₁ ⟨θ, hθ, rfl⟩]
      linarith

private lemma abs_avg_sub_le_of_coord_eq {Ω : Type*} {k : ℕ} {A B : ℝ}
    (w w' : Fin k → Ω) (i₀ : Fin k) (hw : ∀ i, i ≠ i₀ → w i = w' i)
    {q : Ω → ℝ} (hq1 : -A ≤ q (w i₀) ∧ q (w i₀) ≤ B)
    (hq2 : -A ≤ q (w' i₀) ∧ q (w' i₀) ≤ B) :
    |(k : ℝ)⁻¹ * (∑ i : Fin k, q (w i)) - (k : ℝ)⁻¹ * (∑ i : Fin k, q (w' i))| ≤
      (A + B) / (k : ℝ) := by
  have hdiff :
      (k : ℝ)⁻¹ * (∑ i : Fin k, q (w i)) - (k : ℝ)⁻¹ * (∑ i : Fin k, q (w' i)) =
        (k : ℝ)⁻¹ * ∑ i : Fin k, (q (w i) - q (w' i)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hsingle : (∑ i : Fin k, (q (w i) - q (w' i))) = q (w i₀) - q (w' i₀) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (by simp)
    simp [hw i hi]
  rw [hdiff, hsingle, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hq1.2, hq2.1], by linarith [hq2.2, hq1.1]⟩

/-- **Finite-sample variance bound for the supremum RPC estimator (`jRPCEmpirical`).**
Under a second-countable parameter topology with bounded critics valued in `[-α / γ, 1 / β]` and
parameter-continuous evaluations on `Θ`, the variance of `jRPCEmpirical` is bounded by
`(1 / n) * posVarianceBound α β γ + (1 / m) * negVarianceBound α β γ`. -/
theorem variance_jRPCEmpirical_le [TopologicalSpace Θ_type] [SecondCountableTopology Θ_type]
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] {Θ : Set Θ_type}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} (hBounded : IsBoundedCriticFamily Θ F (-α / γ) (1 / β))
    (hCont : ∀ z : 𝒳 × 𝒴, ContinuousOn (fun θ ↦ F θ z) Θ) :
    variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
        jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) ≤
      (1 / (n : ℝ)) * posVarianceBound α β γ + (1 / (m : ℝ)) * negVarianceBound α β γ := by
  set A_pos : ℝ := (2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)
  set B_pos : ℝ := 1 / (2 * β)
  set A_neg : ℝ := α ^ 2 / (2 * γ)
  set B_neg : ℝ := (2 * α * β + γ) / (2 * β ^ 2)
  have hAp : 0 ≤ A_pos := by positivity
  have hBp : 0 ≤ B_pos := by positivity
  have hAn : 0 ≤ A_neg := by positivity
  have hBn : 0 ≤ B_neg := by positivity
  let αSum : Fin n ⊕ Fin m → Type _ := fun _ ↦ 𝒳 × 𝒴
  let μSum : ∀ k : Fin n ⊕ Fin m, Measure (αSum k) :=
    Sum.elim (fun _ : Fin n ↦ P_XY) (fun _ : Fin m ↦ marginalProd P_XY)
  have hprob : ∀ k, IsProbabilityMeasure (μSum k) := fun k ↦ by
    cases k <;> dsimp [μSum] <;> infer_instance
  let e := MeasurableEquiv.sumPiEquivProdPi αSum
  have hmp : MeasurePreserving e (Measure.pi μSum) (rpcSampleMeasure n m P_XY) := by
    rw [rpcSampleMeasure_def]
    exact measurePreserving_sumPiEquivProdPi μSum
  set obsProd : ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) → ℝ :=
    fun s ↦ jRPCEmpirical α β γ Θ F s.1 s.2
  have hmeas_prod : Measurable obsProd :=
    measurable_jRPCEmpirical hα hβ hγ hBounded hCont n m
  set obsPi : (∀ k : Fin n ⊕ Fin m, αSum k) → ℝ := fun w ↦ obsProd (e w)
  have hmeas_pi : Measurable obsPi := hmeas_prod.comp e.measurable
  let c : Fin n ⊕ Fin m → ℝ :=
    Sum.elim (fun _ : Fin n ↦ (A_pos + B_pos) / (n : ℝ))
      (fun _ : Fin m ↦ (A_neg + B_neg) / (m : ℝ))
  have hbd : HasBoundedDifferences obsPi c := by
    rw [hasBoundedDifferences_iff]
    intro k w w' hww'
    simp only [obsPi, obsProd, jRPCEmpirical_def]
    cases k with
    | inl i₀ =>
      simp only [c, Sum.elim_inl]
      have hneg_eq : (e w).2 = (e w').2 := funext fun j ↦ hww' (Sum.inr j) (by simp)
      refine abs_csSup_image_sub_le (C := (A_pos + B_pos) / (n : ℝ)) (by positivity)
        (bddAbove_rpcEmpiricalScore_image hα hβ hγ hBounded (e w).1 (e w).2)
        (bddAbove_rpcEmpiricalScore_image hα hβ hγ hBounded (e w').1 (e w').2) fun θ hθ ↦ ?_
      rw [rpcEmpiricalScore_eq_quadTerms, rpcEmpiricalScore_eq_quadTerms, hneg_eq,
        sub_sub_sub_cancel_right]
      have hF_bdd := (isBoundedCriticFamily_iff.mp hBounded θ hθ).2
      have h1 := posQuadTerm_mem_Icc hα hβ hγ (hF_bdd ((e w).1 i₀))
      have h2 := posQuadTerm_mem_Icc hα hβ hγ (hF_bdd ((e w').1 i₀))
      exact abs_avg_sub_le_of_coord_eq (A := A_pos) (B := B_pos) (e w).1 (e w').1 i₀
        (fun i hi ↦ hww' (Sum.inl i) (by simpa using hi))
        (q := fun z ↦ posQuadTerm β (F θ z))
        ⟨by dsimp only [A_pos]; linarith [h1.1, show -(2 * α * γ + β * α ^ 2) / (2 * γ ^ 2) =
          -((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) by ring], h1.2⟩
        ⟨by dsimp only [A_pos]; linarith [h2.1, show -(2 * α * γ + β * α ^ 2) / (2 * γ ^ 2) =
          -((2 * α * γ + β * α ^ 2) / (2 * γ ^ 2)) by ring], h2.2⟩
    | inr j₀ =>
      simp only [c, Sum.elim_inr]
      have hpos_eq : (e w).1 = (e w').1 := funext fun i ↦ hww' (Sum.inl i) (by simp)
      refine abs_csSup_image_sub_le (C := (A_neg + B_neg) / (m : ℝ)) (by positivity)
        (bddAbove_rpcEmpiricalScore_image hα hβ hγ hBounded (e w).1 (e w).2)
        (bddAbove_rpcEmpiricalScore_image hα hβ hγ hBounded (e w').1 (e w').2) fun θ hθ ↦ ?_
      rw [rpcEmpiricalScore_eq_quadTerms, rpcEmpiricalScore_eq_quadTerms, hpos_eq,
        sub_sub_sub_cancel_left, abs_sub_comm]
      have hF_bdd := (isBoundedCriticFamily_iff.mp hBounded θ hθ).2
      have h1 := negQuadTerm_mem_Icc hα hβ hγ (hF_bdd ((e w).2 j₀))
      have h2 := negQuadTerm_mem_Icc hα hβ hγ (hF_bdd ((e w').2 j₀))
      exact abs_avg_sub_le_of_coord_eq (A := A_neg) (B := B_neg) (e w).2 (e w').2 j₀
        (fun j hj ↦ hww' (Sum.inr j) (by simpa using hj))
        (q := fun z ↦ negQuadTerm α γ (F θ z))
        ⟨by dsimp only [A_neg]; linarith [h1.1, show -(α ^ 2) / (2 * γ) =
          -(α ^ 2 / (2 * γ)) by ring], h1.2⟩
        ⟨by dsimp only [A_neg]; linarith [h2.1, show -(α ^ 2) / (2 * γ) =
          -(α ^ 2 / (2 * γ)) by ring], h2.2⟩
  have hvar_eq : variance obsProd (rpcSampleMeasure n m P_XY) = variance obsPi (Measure.pi μSum) :=
    (hmp.variance_fun_comp hmeas_prod.aemeasurable).symm
  rw [hvar_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have havg_pos : ((A_pos + B_pos) / 2) ^ 2 ≤ posVarianceBound α β γ := by
    rw [posVarianceBound_def]
    rcases le_total A_pos B_pos with h | h
    · exact (sq_le_sq₀ (by positivity) hBp).mpr (by linarith) |>.trans (le_max_right _ _)
    · exact (sq_le_sq₀ (by positivity) hAp).mpr (by linarith) |>.trans (le_max_left _ _)
  have havg_neg : ((A_neg + B_neg) / 2) ^ 2 ≤ negVarianceBound α β γ := by
    rw [negVarianceBound_def]
    rcases le_total A_neg B_neg with h | h
    · exact (sq_le_sq₀ (by positivity) hBn).mpr (by linarith) |>.trans (le_max_right _ _)
    · exact (sq_le_sq₀ (by positivity) hAn).mpr (by linarith) |>.trans (le_max_left _ _)
  calc
    variance obsPi (Measure.pi μSum)
      ≤ (1 / 4 : ℝ) * ∑ k : Fin n ⊕ Fin m, c k ^ 2 := hbd.variance_le μSum hmeas_pi
    _ = (1 / (n : ℝ)) * ((A_pos + B_pos) / 2) ^ 2 +
          (1 / (m : ℝ)) * ((A_neg + B_neg) / 2) ^ 2 := by
        simp only [Fintype.sum_sum_type, c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne, hm_ne]
        ring
    _ ≤ (1 / (n : ℝ)) * posVarianceBound α β γ + (1 / (m : ℝ)) * negVarianceBound α β γ :=
        add_le_add (mul_le_mul_of_nonneg_left havg_pos (by positivity))
          (mul_le_mul_of_nonneg_left havg_neg (by positivity))

/-- Universal `(α, β, γ)`-dependent constants `c₁, c₂ > 0` bounding the finite-sample variance of
`jRPCEmpirical` by `c₁ / n + c₂ / m` uniformly across all probability spaces, sample sizes, and
bounded continuous critic families. -/
theorem exists_variance_jRPCEmpirical_constants {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ [TopologicalSpace Θ_type] [SecondCountableTopology Θ_type]
      {n m : ℕ}, 0 < n → 0 < m → ∀ (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
      (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ),
      IsBoundedCriticFamily Θ F (-α / γ) (1 / β) →
      (∀ z : 𝒳 × 𝒴, ContinuousOn (fun θ ↦ F θ z) Θ) →
      variance (fun s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) ↦
          jRPCEmpirical α β γ Θ F s.1 s.2) (rpcSampleMeasure n m P_XY) ≤
        c₁ / (n : ℝ) + c₂ / (m : ℝ) := by
  refine ⟨posVarianceBound α β γ, posVarianceBound_pos α hβ γ,
    negVarianceBound α β γ, negVarianceBound_pos hα hβ hγ, ?_⟩
  intro _ _ n m hn hm P_XY _ Θ F hBounded hCont
  simpa only [one_div_mul_eq_div] using
    variance_jRPCEmpirical_le hα hβ hγ hn hm P_XY hBounded hCont

end FiniteSampleVariance

end Papers.arxiv_2103_11275
