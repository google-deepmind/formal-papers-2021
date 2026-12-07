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


public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2103_11275.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Covering-Number Uniform Convergence for Empirical RPC

Covering-number uniform convergence bounds for empirical Relative Predictive Coding
(`Ĵ^{m,n}_{RPC}`) over bounded parameter-Lipschitz critic families under standard Lean axioms,
together with the `criticSupBound cL cU ≤ 1` specialization of the quadratic Hoeffding exponent.

## Main declarations

- `Papers.arxiv_2103_11275.rpcCoveringRadius`,
  `Papers.arxiv_2103_11275.rpcCoveringRadius_def`,
  `Papers.arxiv_2103_11275.rpcCoveringRadius_pos`,
  `Papers.arxiv_2103_11275.coveringNumber_rpcCoveringRadius_ne_top`: covering radius
  `ε / (4 * ρ * (1 + α + 2 * (β + γ) * criticSupBound cL cU))` and finiteness of the associated
  compact covering number.
- `Papers.arxiv_2103_11275.measureReal_rpcUniformDiscrepancy_ge_le_covering`,
  `Papers.arxiv_2103_11275.measureReal_rpcUniformDiscrepancy_ge_le_covering_of_supBound_le_one`:
  finite-sample covering-number tail bound with exponent `32 * criticSupBound cL cU ^ 4` and its
  `criticSupBound cL cU ≤ 1` specialization with `32 * criticSupBound cL cU ^ 2`.

## Source correspondence

- `sections/proofs/proof_prop1.tex` (``, ``,
  ``) in `arXiv:2103.11275v3`.

## Formalization Notes

In `sections/proofs/proof_prop1.tex` (``), applying Hoeffding's inequality
to `f_θ(x, y)² ∈ [0, U²]` (`U = criticSupBound cL cU = max |cU| |cL|`) yields squared range width
`(U²)² = U⁴` in `32 * U⁴ * β²` and `32 * U⁴ * γ²` rather than `32 * U² * β²` and `32 * U² * γ²`.
`measureReal_rpcUniformDiscrepancy_ge_le_covering` proves the `U⁴` bound and
`measureReal_rpcUniformDiscrepancy_ge_le_covering_of_supBound_le_one` recovers `U²` when `U ≤ 1`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_11275

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### Covering Radius and Pointwise Perturbation Estimates -/

section CoveringRadiusAndPerturbation

/-- Covering radius `ε / (4 * ρ * (1 + α + 2 * (β + γ) * criticSupBound cL cU))` used to
discretize a `ρ`-parameter-Lipschitz critic family bounded in `[cL, cU]`. -/
noncomputable def rpcCoveringRadius (α β γ cL cU ρ ε : ℝ) : ℝ :=
  ε / (4 * ρ * (1 + α + 2 * (β + γ) * criticSupBound cL cU))

/-- Definitional expansion of `rpcCoveringRadius`. -/
lemma rpcCoveringRadius_def (α β γ cL cU ρ ε : ℝ) :
    rpcCoveringRadius α β γ cL cU ρ ε =
      ε / (4 * ρ * (1 + α + 2 * (β + γ) * criticSupBound cL cU)) := by rfl

private lemma criticRange_pos {cL cU : ℝ} (hc : cL < cU) : 0 < criticRange cL cU := by
  rw [criticRange_def]; linarith

private lemma criticSupBound_nonneg (cL cU : ℝ) : 0 ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]; exact le_max_of_le_left (abs_nonneg cU)

private lemma criticSupBound_pos {cL cU : ℝ} (hc : cL < cU) : 0 < criticSupBound cL cU := by
  rw [criticSupBound_def]
  rcases lt_or_ge 0 cU with hcU | hcU
  · exact lt_max_of_lt_left (abs_pos.mpr hcU.ne')
  · exact lt_max_of_lt_right (abs_pos.mpr (lt_of_lt_of_le hc hcU).ne)

/-- Strict positivity of `rpcCoveringRadius` when `α, β, γ, ρ, ε > 0` and `cL < cU`. -/
theorem rpcCoveringRadius_pos {α β γ cL cU ρ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) (hρ : 0 < ρ) (hε : 0 < ε) :
    0 < rpcCoveringRadius α β γ cL cU ρ ε := by
  rw [rpcCoveringRadius_def]; have := criticSupBound_pos hc; positivity

/-- For any compact parameter set `Θ`, `Metric.coveringNumber` at `rpcCoveringRadius` is finite
(`≠ ⊤`) whenever `α, β, γ, ρ, ε > 0` and `cL < cU`. -/
theorem coveringNumber_rpcCoveringRadius_ne_top {Θ_type : Type*} [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hε : 0 < ε) {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) :
    Metric.coveringNumber
      (Real.toNNReal (rpcCoveringRadius α β γ cL cU ρ ε)) Θ ≠ ⊤ := by
  have hr_ne : Real.toNNReal (rpcCoveringRadius α β γ cL cU ρ ε) ≠ 0 :=
    (Real.toNNReal_pos.mpr (rpcCoveringRadius_pos hα hβ hγ hc hρ hε)).ne'
  obtain ⟨N_set, hN_sub, hN_fin, hN_cov⟩ :=
    Metric.exists_finite_isCover_of_isCompact hr_ne hΘ_comp
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hN_fin)
    (hN_cov.coveringNumber_le_encard hN_sub)

private lemma abs_le_criticSupBound {cL cU u : ℝ} (hL : cL ≤ u) (hU : u ≤ cU) :
    |u| ≤ criticSupBound cL cU := by
  rw [criticSupBound_def]
  rcases le_or_gt 0 u with hu | hu
  · exact (abs_of_nonneg hu).trans_le ((hU.trans (le_abs_self cU)).trans (le_max_left _ _))
  · exact (abs_of_neg hu).trans_le
      (((neg_le_neg hL).trans (neg_le_abs cL)).trans (le_max_right _ _))

private lemma sq_le_criticSupBound_sq {cL cU u : ℝ} (hL : cL ≤ u) (hU : u ≤ cU) :
    u ^ 2 ≤ criticSupBound cL cU ^ 2 := by
  nlinarith [abs_le_criticSupBound hL hU, criticSupBound_nonneg cL cU, sq_abs u, abs_nonneg u]

private lemma abs_sq_sub_sq_le {U u v : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ U) :
    |u ^ 2 - v ^ 2| ≤ 2 * U * |u - v| := by
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le u v).trans (by linarith)) (abs_nonneg _)

private noncomputable def empMean {Z : Type*} {N : ℕ} (s : Fin N → Z) (g : Z → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, g (s i)

private lemma abs_emp_sub_pop_perturb {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) (s : Fin N → Z)
    {g₁ g₂ : Z → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    {B : ℝ} (hB : ∀ z, |g₁ z - g₂ z| ≤ B) :
    |empMean s g₁ - ∫ z, g₁ z ∂μ| ≤ |empMean s g₂ - ∫ z, g₂ z ∂μ| + 2 * B := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hemp : |empMean s g₁ - empMean s g₂| ≤ B := by
    dsimp only [empMean]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNR)]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hB (s i))) (inv_nonneg.mpr hNR.le)).trans_eq
      (by simp [inv_mul_cancel_left₀ hNR.ne'])
  have hpop : |(∫ z, g₁ z ∂μ) - ∫ z, g₂ z ∂μ| ≤ B := by
    rw [← integral_sub hg₁ hg₂]
    exact ((by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z ↦ g₁ z - g₂ z) :
        |∫ z, (g₁ z - g₂ z) ∂μ| ≤ ∫ z, |g₁ z - g₂ z| ∂μ).trans
      (integral_mono (hg₁.sub hg₂).abs (integrable_const B) hB)).trans_eq (by simp)
  have htri : |empMean s g₁ - ∫ z, g₁ z ∂μ| ≤ |empMean s g₂ - ∫ z, g₂ z ∂μ| +
      |empMean s g₁ - empMean s g₂| + |(∫ z, g₁ z ∂μ) - ∫ z, g₂ z ∂μ| := by
    rw [show empMean s g₁ - ∫ z, g₁ z ∂μ = (empMean s g₂ - ∫ z, g₂ z ∂μ) +
      (empMean s g₁ - empMean s g₂) + -((∫ z, g₁ z ∂μ) - ∫ z, g₂ z ∂μ) by ring]
    have h1 := abs_add_le
      ((empMean s g₂ - ∫ z, g₂ z ∂μ) + (empMean s g₁ - empMean s g₂))
      (-((∫ z, g₁ z ∂μ) - ∫ z, g₂ z ∂μ))
    have h2 := abs_add_le (empMean s g₂ - ∫ z, g₂ z ∂μ) (empMean s g₁ - empMean s g₂)
    rw [abs_neg] at h1
    linarith
  linarith

private noncomputable def fourTermSum {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  |empMean posSamples f - ∫ z, f z ∂P_XY| +
    α * |empMean negSamples f - ∫ z, f z ∂marginalProd P_XY| +
    (β / 2) * |empMean posSamples (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂P_XY| +
    (γ / 2) * |empMean negSamples (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂marginalProd P_XY|

private lemma abs_four_combo_le {α β γ d₁ d₂ d₃ d₄ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    |(d₁ + -α * d₂) + (-(β / 2) * d₃ + -(γ / 2) * d₄)| ≤
      |d₁| + α * |d₂| + (β / 2) * |d₃| + (γ / 2) * |d₄| := by
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_eq ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg, abs_of_nonneg hα,
    abs_of_nonneg (by positivity : 0 ≤ β / 2), abs_of_nonneg (by positivity : 0 ≤ γ / 2)]
  ring

private lemma integrable_and_sq_of_bounded {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] {f : 𝒳 × 𝒴 → ℝ} {cL cU : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    Integrable f μ ∧ Integrable (fun z ↦ f z ^ 2) μ := by
  have hmem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable (criticSupBound cL cU)
    (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le
      (abs_le_criticSupBound (hf_bdd z).1 (hf_bdd z).2))
  exact ⟨hmem.integrable one_le_two, hmem.integrable_sq⟩

private lemma abs_score_diff_le_fourTermSum_add_half {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴)
    {θ θk : Θ_type} (hθ : θ ∈ Θ) (hθk : θk ∈ Θ)
    (hdist : dist θ θk ≤ rpcCoveringRadius α β γ cL cU ρ ε) :
    |rpcEmpiricalScore α β γ posSamples negSamples (F θ) - rpcPopulationScore α β γ P_XY (F θ)| ≤
      fourTermSum α β γ P_XY posSamples negSamples (F θk) + ε / 2 := by
  obtain ⟨hmeas₁, hbdd₁⟩ := (isBoundedCriticFamily_iff.mp hBound) θ hθ
  obtain ⟨hmeas₂, hbdd₂⟩ := (isBoundedCriticFamily_iff.mp hBound) θk hθk
  obtain ⟨hintP₁, hintPsq₁⟩ := integrable_and_sq_of_bounded P_XY hmeas₁ hbdd₁
  obtain ⟨hintP₂, hintPsq₂⟩ := integrable_and_sq_of_bounded P_XY hmeas₂ hbdd₂
  obtain ⟨hintQ₁, hintQsq₁⟩ := integrable_and_sq_of_bounded (marginalProd P_XY) hmeas₁ hbdd₁
  obtain ⟨hintQ₂, hintQsq₂⟩ := integrable_and_sq_of_bounded (marginalProd P_XY) hmeas₂ hbdd₂
  set U := criticSupBound cL cU
  have hU_pos : 0 < U := criticSupBound_pos hc
  have hpt_lin : ∀ z, |F θ z - F θk z| ≤ ρ * dist θ θk := fun z ↦
    (isSmoothCriticFamily_iff.mp hSmooth) z θ hθ θk hθk
  have hpt_sq : ∀ z, |F θ z ^ 2 - F θk z ^ 2| ≤ 2 * U * ρ * dist θ θk := fun z ↦
    (abs_sq_sub_sq_le (abs_le_criticSupBound (hbdd₁ z).1 (hbdd₁ z).2)
      (abs_le_criticSupBound (hbdd₂ z).1 (hbdd₂ z).2)).trans
      ((mul_le_mul_of_nonneg_left (hpt_lin z) (by positivity)).trans_eq (by ring))
  have ht₁ := abs_emp_sub_pop_perturb P_XY hn posSamples hintP₁ hintP₂ hpt_lin
  have ht₂ := abs_emp_sub_pop_perturb (marginalProd P_XY) hm negSamples hintQ₁ hintQ₂ hpt_lin
  have ht₃ := abs_emp_sub_pop_perturb P_XY hn posSamples hintPsq₁ hintPsq₂ hpt_sq
  have ht₄ := abs_emp_sub_pop_perturb (marginalProd P_XY) hm negSamples hintQsq₁ hintQsq₂ hpt_sq
  have hscore_le : |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
      rpcPopulationScore α β γ P_XY (F θ)| ≤
      fourTermSum α β γ P_XY posSamples negSamples (F θ) := by
    rw [rpcEmpiricalScore_def, rpcPopulationScore_def]
    dsimp only [fourTermSum, empMean]
    simp only [← Finset.mul_sum]
    exact (abs_four_combo_le hα.le hβ.le hγ.le).trans_eq' (congrArg abs (by ring))
  have hsum_le : fourTermSum α β γ P_XY posSamples negSamples (F θ) ≤
      fourTermSum α β γ P_XY posSamples negSamples (F θk) +
        2 * ρ * (1 + α + 2 * (β + γ) * U) * dist θ θk := by
    dsimp only [fourTermSum]
    have h2 := mul_le_mul_of_nonneg_left ht₂ hα.le
    have h3 := mul_le_mul_of_nonneg_left ht₃ (by positivity : 0 ≤ β / 2)
    have h4 := mul_le_mul_of_nonneg_left ht₄ (by positivity : 0 ≤ γ / 2)
    have hextra : 0 ≤ 2 * ρ * (β + γ) * U * dist θ θk := by
      have := dist_nonneg (x := θ) (y := θk); positivity
    linarith
  have hrad_le : 2 * ρ * (1 + α + 2 * (β + γ) * U) * dist θ θk ≤ ε / 2 := by
    have hpos_inner : 0 < 1 + α + 2 * (β + γ) * U := by positivity
    refine (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_
    rw [rpcCoveringRadius_def]
    change 2 * ρ * (1 + α + 2 * (β + γ) * U) *
      (ε / (4 * ρ * (1 + α + 2 * (β + γ) * U))) = ε / 2
    field_simp [hρ.ne', hpos_inner.ne']; ring
  linarith

end CoveringRadiusAndPerturbation

/-! ### Hoeffding Concentration and Covering-Number Uniform Convergence -/

section CoveringEstimationBound

private lemma measureReal_pi_abs_empMean_sub_integral_ge_le {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N)
    {g : Z → ℝ} (hg : Measurable g) {a b : ℝ} (hab : a < b)
    (hg_bdd : ∀ z, g z ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N ↦ μ).real {ω | t ≤ |empMean ω g - ∫ z, g z ∂μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  set ν := Measure.pi fun _ : Fin N ↦ μ
  set μg := ∫ z, g z ∂μ
  let Y : Z → ℝ := fun z ↦ g z - μg
  set c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hsubG_one : HasSubgaussianMGF Y c₀ μ :=
    hasSubgaussianMGF_of_mem_Icc hg.aemeasurable (ae_of_all _ hg_bdd)
  have hsubG_coord : ∀ i : Fin N,
      HasSubgaussianMGF (fun ω : Fin N → Z ↦ Y (ω i)) c₀ ν := fun i ↦ by
    change HasSubgaussianMGF (Y ∘ fun ω : Fin N → Z ↦ ω i) c₀ ν
    refine HasSubgaussianMGF.of_map
      (measurable_pi_apply (X := fun _ : Fin N ↦ Z) i).aemeasurable ?_
    rwa [(measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq]
  have hindep : iIndepFun (fun (i : Fin N) (ω : Fin N → Z) ↦ Y (ω i)) ν :=
    iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ : Fin N ↦ Y)
      fun _ ↦ (hg.sub measurable_const).aemeasurable
  let S : (Fin N → Z) → ℝ := fun ω ↦ ∑ i : Fin N, Y (ω i)
  have hsubG_S : HasSubgaussianMGF S (∑ _i : Fin N, c₀) ν :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep fun i _ ↦ hsubG_coord i
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNt : 0 ≤ (N : ℝ) * t := mul_nonneg hNR.le ht
  have hevent_sub : {ω : Fin N → Z | t ≤ |empMean ω g - μg|} ⊆
      {ω | (N : ℝ) * t ≤ S ω} ∪ {ω | (N : ℝ) * t ≤ (-S) ω} := fun ω hω ↦ by
    change t ≤ |empMean ω g - μg| at hω
    have hmean : empMean ω g - μg = (N : ℝ)⁻¹ * S ω := by
      dsimp only [empMean, S, Y, μg]; rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNR.ne']
    rw [hmean, abs_mul, abs_of_pos (inv_pos.mpr hNR)] at hω
    have hmul := mul_le_mul_of_nonneg_left hω hNR.le
    rw [mul_inv_cancel_left₀ hNR.ne'] at hmul
    exact le_abs.mp hmul
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hexp_eq : -(((N : ℝ) * t) ^ 2) / (2 * ((∑ _i : Fin N, c₀ : ℝ≥0) : ℝ)) =
      -2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    have hc_eq : (2 : ℝ) * ((∑ _i : Fin N, c₀ : ℝ≥0) : ℝ) = (N : ℝ) * (b - a) ^ 2 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast, c₀, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
        coe_nnNorm, Real.norm_of_nonneg hba_pos.le]
      ring
    rw [hc_eq]; field_simp [hNR.ne', hba_pos.ne']
  calc ν.real {ω | t ≤ |empMean ω g - μg|}
      ≤ ν.real {ω | (N : ℝ) * t ≤ S ω} + ν.real {ω | (N : ℝ) * t ≤ (-S) ω} :=
        (measureReal_mono hevent_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-(((N : ℝ) * t) ^ 2) / (2 * ((∑ _i : Fin N, c₀ : ℝ≥0) : ℝ))) +
          Real.exp (-(((N : ℝ) * t) ^ 2) / (2 * ((∑ _i : Fin N, c₀ : ℝ≥0) : ℝ))) :=
        add_le_add (hsubG_S.measure_ge_le hNt) (hsubG_S.neg.measure_ge_le hNt)
    _ = 2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by rw [hexp_eq]; ring

private lemma measureReal_prod_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ₁ : Measure A) (μ₂ : Measure B) [IsProbabilityMeasure μ₂]
    (E : Set A) : (μ₁.prod μ₂).real {p : A × B | p.1 ∈ E} = μ₁.real E := by
  have heq : {p : A × B | p.1 ∈ E} = E ×ˢ Set.univ := by ext p; simp
  rw [heq, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real]

private lemma measureReal_prod_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ₁ : Measure A) (μ₂ : Measure B) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (E : Set B) : (μ₁.prod μ₂).real {p : A × B | p.2 ∈ E} = μ₂.real E := by
  have heq : {p : A × B | p.2 ∈ E} = Set.univ ×ˢ E := by ext p; simp
  rw [heq, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]

private lemma measureReal_fourTermSum_ge_le {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {α β γ cL cU ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU) (hε : 0 < ε)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f : 𝒳 × 𝒴 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ z, cL ≤ f z ∧ f z ≤ cU) :
    (rpcSampleMeasure n m P_XY).real {s | ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 f} ≤
      2 * (Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2)) +
        Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2 * α ^ 2)) +
        Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * β ^ 2)) +
        Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * γ ^ 2))) := by
  set M := criticRange cL cU
  set U := criticSupBound cL cU
  have hM_pos : 0 < M := criticRange_pos hc
  have hU_pos : 0 < U := criticSupBound_pos hc
  have hf2_meas : Measurable (fun z ↦ f z ^ 2) := hf_meas.pow_const 2
  have hf2_Icc : ∀ z, f z ^ 2 ∈ Set.Icc 0 (U ^ 2) := fun z ↦
    ⟨sq_nonneg _, sq_le_criticSupBound_sq (hf_bdd z).1 (hf_bdd z).2⟩
  let E₁ : Set (Fin n → 𝒳 × 𝒴) := {u | ε / 8 ≤ |empMean u f - ∫ z, f z ∂P_XY|}
  let E₂ : Set (Fin m → 𝒳 × 𝒴) :=
    {v | ε / (8 * α) ≤ |empMean v f - ∫ z, f z ∂marginalProd P_XY|}
  let E₃ : Set (Fin n → 𝒳 × 𝒴) :=
    {u | ε / (8 * β) ≤ |empMean u (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂P_XY|}
  let E₄ : Set (Fin m → 𝒳 × 𝒴) :=
    {v | ε / (8 * γ) ≤ |empMean v (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂marginalProd P_XY|}
  have hsub : {s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) |
        ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 f} ⊆
      (({s | s.1 ∈ E₁} ∪ {s | s.2 ∈ E₂}) ∪ ({s | s.1 ∈ E₃} ∪ {s | s.2 ∈ E₄})) := by
    intro s hs
    change ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 f at hs
    simp only [Set.mem_union, Set.mem_ofPred, E₁, E₂, E₃, E₄]
    by_contra! hnot
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hnot
    have h2' : α * |empMean s.2 f - ∫ z, f z ∂marginalProd P_XY| < ε / 8 := by
      rw [← lt_div_iff₀' hα, div_div]; exact h2
    have h3' : β * |empMean s.1 (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂P_XY| < ε / 8 := by
      rw [← lt_div_iff₀' hβ, div_div]; exact h3
    have h4' : γ * |empMean s.2 (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂marginalProd P_XY| < ε / 8 := by
      rw [← lt_div_iff₀' hγ, div_div]; exact h4
    dsimp only [fourTermSum] at hs
    nlinarith [abs_nonneg (empMean s.1 (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂P_XY),
      abs_nonneg (empMean s.2 (fun z ↦ f z ^ 2) - ∫ z, f z ^ 2 ∂marginalProd P_XY)]
  have hb₁ : (Measure.pi fun _ : Fin n ↦ P_XY).real E₁ ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (32 * M ^ 2)) :=
    (measureReal_pi_abs_empMean_sub_integral_ge_le P_XY hn hf_meas hc hf_bdd
      (by positivity)).trans_eq (by
      congr 2; rw [show cU - cL = M from (criticRange_def cL cU).symm]
      field_simp [hM_pos.ne']; ring)
  have hb₂ : (Measure.pi fun _ : Fin m ↦ marginalProd P_XY).real E₂ ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / (32 * M ^ 2 * α ^ 2)) :=
    (measureReal_pi_abs_empMean_sub_integral_ge_le (marginalProd P_XY) hm hf_meas hc hf_bdd
      (by positivity)).trans_eq (by
      congr 2; rw [show cU - cL = M from (criticRange_def cL cU).symm]
      field_simp [hM_pos.ne', hα.ne']; ring)
  have hb₃ : (Measure.pi fun _ : Fin n ↦ P_XY).real E₃ ≤
      2 * Real.exp (-(n : ℝ) * ε ^ 2 / (32 * U ^ 4 * β ^ 2)) :=
    (measureReal_pi_abs_empMean_sub_integral_ge_le P_XY hn hf2_meas (sq_pos_of_pos hU_pos) hf2_Icc
      (by positivity)).trans_eq (by congr 2; rw [sub_zero]; field_simp [hU_pos.ne', hβ.ne']; ring)
  have hb₄ : (Measure.pi fun _ : Fin m ↦ marginalProd P_XY).real E₄ ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / (32 * U ^ 4 * γ ^ 2)) :=
    (measureReal_pi_abs_empMean_sub_integral_ge_le (marginalProd P_XY) hm hf2_meas
      (sq_pos_of_pos hU_pos) hf2_Icc (by positivity)).trans_eq
      (by congr 2; rw [sub_zero]; field_simp [hU_pos.ne', hγ.ne']; ring)
  rw [rpcSampleMeasure_def]
  set μ_pos := Measure.pi fun _ : Fin n ↦ P_XY
  set μ_neg := Measure.pi fun _ : Fin m ↦ marginalProd P_XY
  calc (μ_pos.prod μ_neg).real {s | ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 f}
      ≤ ((μ_pos.prod μ_neg).real {s | s.1 ∈ E₁} + (μ_pos.prod μ_neg).real {s | s.2 ∈ E₂}) +
          ((μ_pos.prod μ_neg).real {s | s.1 ∈ E₃} + (μ_pos.prod μ_neg).real {s | s.2 ∈ E₄}) :=
        ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
          (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ = (μ_pos.real E₁ + μ_neg.real E₂) + (μ_pos.real E₃ + μ_neg.real E₄) := by
        rw [measureReal_prod_fst μ_pos μ_neg E₁, measureReal_prod_snd μ_pos μ_neg E₂,
          measureReal_prod_fst μ_pos μ_neg E₃, measureReal_prod_snd μ_pos μ_neg E₄]
    _ ≤ 2 * (Real.exp (-(n : ℝ) * ε ^ 2 / (32 * M ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * M ^ 2 * α ^ 2)) +
          Real.exp (-(n : ℝ) * ε ^ 2 / (32 * U ^ 4 * β ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * U ^ 4 * γ ^ 2))) := by linarith

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, μ.real (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    linarith [measureReal_union_le (μ := μ) (A a) (⋃ x ∈ T, A x), ih]

/-- Covering-number tail bound for uniform empirical RPC estimation discrepancy: on any compact
parameter set `Θ` with `IsBoundedCriticFamily Θ F cL cU` (`cL < cU`) and
`IsSmoothCriticFamily Θ F ρ` (`ρ > 0`), the probability that `rpcUniformDiscrepancy` is at least
`ε > 0` is bounded in terms of `Metric.coveringNumber` at `rpcCoveringRadius` and four Hoeffding
exponential terms with quadratic range denominator `32 * criticSupBound cL cU ^ 4`. -/
theorem measureReal_rpcUniformDiscrepancy_ge_le_covering {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hε : 0 < ε) (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (rpcSampleMeasure n m P_XY).real
      {s | ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2} ≤
      2 * ((Metric.coveringNumber
          (Real.toNNReal (rpcCoveringRadius α β γ cL cU ρ ε)) Θ).toNat : ℝ) *
        (Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2 * α ^ 2)) +
          Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * β ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * γ ^ 2))) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · have hemp : {s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) |
        ε ≤ rpcUniformDiscrepancy α β γ P_XY ∅ F s.1 s.2} = ∅ := by
      ext s; simp [rpcUniformDiscrepancy_empty, not_le.mpr hε]
    rw [hemp, Metric.coveringNumber_empty]; simp
  · set r_real := rpcCoveringRadius α β γ cL cU ρ ε
    have hr_pos : 0 < r_real := rpcCoveringRadius_pos hα hβ hγ hc hρ hε
    set r : ℝ≥0 := Real.toNNReal r_real
    have hr_coe : (r : ℝ) = r_real := Real.coe_toNNReal r_real hr_pos.le
    have hcov_ne_top : Metric.coveringNumber r Θ ≠ ⊤ :=
      coveringNumber_rpcCoveringRadius_ne_top hα hβ hγ hc hρ hε hΘ_comp
    obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_encard⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
    let Cf : Finset Θ_type := hC_fin.toFinset
    have hCf_ne : Cf.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Set.Finite.toFinset_eq_empty]
      exact (hC_cov.nonempty hΘ_ne).ne_empty
    have hcard_eq : Cf.card = (Metric.coveringNumber r Θ).toNat := by
      have henc : (Cf.card : ℕ∞) = Metric.coveringNumber r Θ := by
        rw [← hC_encard, ← hC_fin.encard_eq_coe_toFinset_card]
      rw [← henc]; rfl
    have hevent_sub : {s : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) |
          ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2} ⊆
        ⋃ θk ∈ Cf, {s | ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 (F θk)} := by
      intro s hs
      change ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 at hs
      let maxVal := Cf.sup' hCf_ne fun θk ↦ fourTermSum α β γ P_XY s.1 s.2 (F θk)
      have hsup_le : rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2 ≤ maxVal + ε / 2 := by
        rw [rpcUniformDiscrepancy_def]
        refine csSup_le (hΘ_ne.image _) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        obtain ⟨θk, hθkC, hed⟩ := hC_cov hθ
        have hdist : dist θ θk ≤ r_real := by
          have hed' : ENNReal.ofReal (dist θ θk) ≤ (r : ℝ≥0∞) := by simpa [edist_dist] using hed
          have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hed'
          rwa [ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal, hr_coe] at htr
        have h1 := abs_score_diff_le_fourTermSum_add_half hα hβ hγ hc hρ P_XY hBound hSmooth hn hm
          s.1 s.2 hθ (hC_sub hθkC) hdist
        have h2 : fourTermSum α β γ P_XY s.1 s.2 (F θk) ≤ maxVal :=
          Finset.le_sup' (fun u ↦ fourTermSum α β γ P_XY s.1 s.2 (F u))
            (hC_fin.mem_toFinset.mpr hθkC)
        linarith
      obtain ⟨θk, hθkCf, hmax_eq⟩ :=
        Finset.exists_mem_eq_sup' hCf_ne (fun u ↦ fourTermSum α β γ P_XY s.1 s.2 (F u))
      exact Set.mem_biUnion hθkCf (by change ε / 2 ≤ _; linarith)
    set tailBound := Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2)) +
      Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2 * α ^ 2)) +
      Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * β ^ 2)) +
      Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 4 * γ ^ 2))
    calc (rpcSampleMeasure n m P_XY).real
          {s | ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2}
        ≤ ∑ θk ∈ Cf, (rpcSampleMeasure n m P_XY).real
            {s | ε / 2 ≤ fourTermSum α β γ P_XY s.1 s.2 (F θk)} :=
          (measureReal_mono hevent_sub (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le _ Cf _)
      _ ≤ ∑ _θk ∈ Cf, 2 * tailBound := Finset.sum_le_sum fun θk hθkCf ↦ by
          obtain ⟨hmeas, hbdd⟩ := (isBoundedCriticFamily_iff.mp hBound) θk
            (hC_sub (hC_fin.mem_toFinset.mp hθkCf))
          exact measureReal_fourTermSum_ge_le hα hβ hγ hc hε P_XY hn hm hmeas hbdd
      _ = 2 * ((Metric.coveringNumber r Θ).toNat : ℝ) * tailBound := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring

/-- Specialization of `measureReal_rpcUniformDiscrepancy_ge_le_covering` when
`criticSupBound cL cU ≤ 1`: since `criticSupBound cL cU ^ 4 ≤ criticSupBound cL cU ^ 2`, the
exponential tail bound with `32 * criticSupBound cL cU ^ 2` holds verbatim. -/
theorem measureReal_rpcUniformDiscrepancy_ge_le_covering_of_supBound_le_one {𝒳 𝒴 Θ_type : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [PseudoMetricSpace Θ_type]
    {α β γ cL cU ρ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : cL < cU)
    (hρ : 0 < ρ) (hε : 0 < ε) (hU_le : criticSupBound cL cU ≤ 1)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY]
    {Θ : Set Θ_type} (hΘ_comp : IsCompact Θ) {F : Θ_type → 𝒳 × 𝒴 → ℝ}
    (hBound : IsBoundedCriticFamily Θ F cL cU) (hSmooth : IsSmoothCriticFamily Θ F ρ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (rpcSampleMeasure n m P_XY).real
      {s | ε ≤ rpcUniformDiscrepancy α β γ P_XY Θ F s.1 s.2} ≤
      2 * ((Metric.coveringNumber
          (Real.toNNReal (rpcCoveringRadius α β γ cL cU ρ ε)) Θ).toNat : ℝ) *
        (Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticRange cL cU ^ 2 * α ^ 2)) +
          Real.exp (-(n : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 2 * β ^ 2)) +
          Real.exp (-(m : ℝ) * ε ^ 2 / (32 * criticSupBound cL cU ^ 2 * γ ^ 2))) := by
  refine (measureReal_rpcUniformDiscrepancy_ge_le_covering hα hβ hγ hc hρ hε P_XY hΘ_comp
    hBound hSmooth hn hm).trans ?_
  set U := criticSupBound cL cU
  have hU_pos : 0 < U := criticSupBound_pos hc
  have hU4_le : U ^ 4 ≤ U ^ 2 := by
    have hv1 : U ^ 2 ≤ 1 := by nlinarith
    have hprod : 0 ≤ U ^ 2 * (1 - U ^ 2) := mul_nonneg (sq_nonneg U) (sub_nonneg.mpr hv1)
    linarith [show U ^ 2 * (1 - U ^ 2) = U ^ 2 - U ^ 4 by ring]
  have hexp_mono : ∀ (k : ℕ) {w : ℝ}, 0 < w →
      Real.exp (-(k : ℝ) * ε ^ 2 / (32 * U ^ 4 * w ^ 2)) ≤
        Real.exp (-(k : ℝ) * ε ^ 2 / (32 * U ^ 2 * w ^ 2)) := fun k {w} hw ↦ by
    rw [neg_mul, neg_div, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by nlinarith [sq_pos_of_pos hw])))
  exact mul_le_mul_of_nonneg_left (by linarith [hexp_mono n hβ, hexp_mono m hγ]) (by positivity)

end CoveringEstimationBound

end Papers.arxiv_2103_11275
